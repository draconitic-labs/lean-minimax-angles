module

public import Minimax.System
public meta import Lean

/-!
# Replaying the order tree

A node branches on a triangle in colex order. Each leaf lists the
inequalities of one directed cycle. The elaborator only constructs
applications of the lemmas in System. The kernel checks the endpoints,
the signs and the scope of every hypothesis.
-/

public meta section
open Lean Elab Term
namespace Minimax.Replay

private structure Edge where
  i : Expr
  j : Expr
  value : Expr
  deriving Inhabited

private structure Triangle where
  p : Edge
  r : Edge
  q : Edge
  deriving Inhabited

private structure Table where
  n : Expr
  t : Expr
  diagram : Expr
  edges : Array Edge
  triangles : Array Triangle

private def table (n t : Nat) (d : Expr) : Table := Id.run do
  let (N,T) := (mkRawNatLit n,mkRawNatLit t)
  let mut edges := #[]
  let mut triangles := #[]
  for j in [1:n] do
    for i in [:j] do
      let x := mkRawNatLit i
      let y := mkRawNatLit j
      edges := edges.push (⟨x,y,mkAppN (mkConst ``Diagram.d) #[N,T,d,x,y]⟩ : Edge)
  let get := fun i j => edges[j*(j-1)/2+i]!
  for k in [2:n] do
    for j in [1:k] do
      for i in [:j] do
        triangles := triangles.push (⟨get i j,get i k,get j k⟩ : Triangle)
  return ⟨N,T,d,edges,triangles⟩

private def refl : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def turn (t : Expr) (p r q : Edge) :=
  mkApp4 (mkConst ``Turn) t p.value r.value q.value

private structure Step where
  start : Expr
  finish : Expr
  weight : Option Int
  proof : Expr
  deriving Inhabited

private def step (m : Table) (t : Nat) (scope : List Nat) (code : Nat) : Except String Step := do
  if code < 4096 then
    let x := m.edges[code/64]!
    let y := m.edges[code%64]!
    if code/64 = 0 then
      return ⟨x.value,y.value,none,
        mkAppN (mkConst ``Diagram.least) #[m.n,m.t,m.diagram,y.i,y.j]⟩
    return ⟨x.value,y.value,some (-(t:Int)),
      mkAppN (mkConst ``Diagram.spread) #[m.n,m.t,m.diagram,x.i,x.j,y.i,y.j]⟩
  let c := code-4096
  let h := scope.findIdx (· == c/5)
  if h == scope.length then throw s!"inactive hypothesis {code}"
  let ⟨i,r,j⟩ := m.triangles[c/10]!
  let (p,q) := if c/5%2 == 0 then (i,j) else (j,i)
  let a := mkProj ``Turn (c%5) (mkBVar h)
  match c%5 with
  | 0 => return ⟨p.value,r.value,some 0,a⟩
  | 1 => return ⟨r.value,q.value,some 0,a⟩
  | 2 => return ⟨p.value,q.value,some 2,a⟩
  | 3 => return ⟨q.value,r.value,some (2-(t:Int)),a⟩
  | _ => return ⟨r.value,p.value,some (2-(t:Int)),a⟩

private def number (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"expected a number, found {s}"

private def cycle (m : Table) (t : Nat) (scope : List Nat) (codes : List String) :
    Except String Expr := do
  let first :: rest ← codes.mapM (fun s => do step m t scope (← number s))
    | throw "empty cycle"
  let some w := first.weight | throw "first arc must be strict"
  let mut weight := w
  let mut proof := first.proof
  let mut start := first.start
  for s in rest.reverse do
    if s.finish != start then throw "disconnected cycle"
    if let some u := s.weight then
      proof := mkAppN (mkConst ``compose)
        #[s.start,start,first.finish,toExpr u,toExpr weight,s.proof,proof]
      weight := u+weight
    else
      proof := mkAppN (mkConst ``weaken)
        #[s.start,start,first.finish,toExpr weight,s.proof,proof]
    start := s.start
  if start != first.finish || weight < 0 then throw "cycle fails to close"
  return mkApp4 (mkConst ``impossible) start (toExpr weight) proof refl

private partial def tree (m : Table) (t : Nat) (scope : List Nat) (lines : List String) :
    Except String (Expr × List String) := do
  let line :: more := lines | throw "truncated tree"
  if line.startsWith "!" then
    return (← cycle m t scope (line.splitOn " ").tail, more)
  let i ← number line
  let ⟨p,r,q⟩ := m.triangles[i]!
  let (a,mid) ← tree m t ((2*i)::scope) more
  let (b,rest) ← tree m t ((2*i+1)::scope) mid
  let left := mkLambda `h .default (turn m.t p r q) a
  let right := mkLambda `h .default (turn m.t q r p) b
  return (mkAppN (mkConst ``Minimax.split)
    #[m.n,m.t,m.diagram,p.i,p.j,q.j,refl,left,right],rest)

elab "cycleTree " n:num t:num d:ident payload:term : term => do
  let f ← elabTerm d none
  let .lit (.strVal s) ← elabTerm payload (some (mkConst ``String))
    | throwError "expected a string literal"
  let m := table n.getNat t.getNat f
  match tree m t.getNat [] (s.trimAscii.toString.splitOn "\n") with
  | .ok (proof,[]) => return proof
  | .ok _ => throwError "unused part of certificate"
  | .error e => throwError "{e}"

end Minimax.Replay
