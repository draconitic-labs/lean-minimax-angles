module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Directed inequalities from an ordered plane configuration

A diagram uses directions in units of π/T. For a triangle with vertices
i < j < k, the slope of ik lies strictly between those of ij and jk.
A strict violation of the minimax bound puts the three additional
constraints in 'Turn' on these slopes. Every inconsistency below will
be witnessed by an ordinary chain of strict real inequalities.
-/

@[expose] public section

namespace Minimax

def Arc (x y : ℝ) (w : ℤ) : Prop := x + (w : ℝ) < y

theorem compose {x y z : ℝ} {u v : ℤ}
    (a : Arc x y u) (b : Arc y z v) : Arc x z (u+v) := by
  unfold Arc at *
  rw [Int.cast_add]
  linarith

theorem weaken {x y z : ℝ} {w : ℤ} (a : x ≤ y) (b : Arc y z w) : Arc x z w :=
  lt_of_le_of_lt (add_le_add_left a _) b

theorem impossible {x : ℝ} {w : ℤ} (a : Arc x x w) (b : decide (0 ≤ w) = true) :
    False := by
  have h : (0:ℝ) ≤ (w:ℝ) := by exact_mod_cast (of_decide_eq_true b)
  exact (not_lt_of_ge (le_add_of_nonneg_right h)) a

structure Turn (T : ℕ) (p r q : ℝ) : Prop where
  left : Arc p r 0
  right : Arc r q 0
  wide : Arc p q 2
  second : Arc q r (2 - T)
  first : Arc r p (2 - T)

structure Diagram (N T : ℕ) where
  d : ℕ → ℕ → ℝ
  spread : ∀ i j k l, Arc (d i j) (d k l) (-T : ℤ)
  least : ∀ i j, d 0 1 ≤ d i j
  turn : ∀ i j k, i < j → j < k → k < N →
    Turn T (d i j) (d i k) (d j k) ∨ Turn T (d j k) (d i k) (d i j)

theorem split {N T : ℕ} (D : Diagram N T) (i j k : ℕ)
    (h : decide (i < j ∧ j < k ∧ k < N) = true)
    (a : Turn T (D.d i j) (D.d i k) (D.d j k) → False)
    (b : Turn T (D.d j k) (D.d i k) (D.d i j) → False) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true h
  exact (D.turn i j k h₁ h₂ h₃).elim a b

end Minimax
