module

public import Erdos504Sendov.Defs
import Mathlib.Tactic

/-!
# A supporting edge

Rotate and scale the coordinate frame so that the bottom two
points have the same height. Ties at any height are ordered from
left to right. This allows *all* forward edges to use one branch of
arg, including horizontal edges.
-/

namespace Minimax
open Real

private noncomputable def key (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.im, z.re)

private theorem key_inj : Function.Injective key := by
  intro x y h
  have e : (x.im,x.re) = (y.im,y.re) := toLex.injective h
  exact Complex.ext (congrArg Prod.snd e) (congrArg Prod.fst e)

private theorem limits {x y : ℂ} (h : key x ≤ key y) :
    (y-x).arg ∈ Set.Ico 0 π := by
  obtain ⟨hi,hr⟩ := Prod.Lex.toLex_le_toLex'.mp h
  change x.im ≤ y.im at hi
  change x.im = y.im → x.re ≤ y.re at hr
  refine ⟨Complex.arg_nonneg_iff.mpr ?_,Complex.arg_lt_pi_iff.mpr ?_⟩
  · rw [Complex.sub_im]
    exact sub_nonneg.mpr hi
  · rw [Complex.sub_im,Complex.sub_re]
    exact or_iff_not_imp_right.mpr fun e => sub_nonneg.mpr (hr (sub_eq_zero.mp (not_ne_iff.mp e)).symm)

private theorem support (S : Finset ℂ) (hS : 1 < S.card) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ p ∈ S, ∃ q ∈ S,
      q ≠ p ∧ (c*q).im = (c*p).im ∧ ∀ z ∈ S, (c*p).im ≤ (c*z).im := by
  classical
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image key (Finset.card_pos.mp (by omega))
  have hne : (S.erase p).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem hp]
    omega
  obtain ⟨q,hq,hle⟩ := (S.erase p).exists_min_image (fun x => (x-p).arg) hne
  obtain ⟨hqp,hqm⟩ := Finset.mem_erase.mp hq
  have hd := sub_ne_zero.mpr hqp
  have ha := limits (hmin q hqm)
  let c := (q-p)⁻¹
  refine ⟨c,inv_ne_zero hd,p,hp,q,hqm,hqp,?_,?_⟩
  · rw [← sub_eq_zero, ← Complex.sub_im, ← mul_sub,
      show c * (q-p) = 1 from inv_mul_cancel₀ hd, Complex.one_im]
  intro z hz
  by_cases e : z = p
  · exact e ▸ le_rfl
  have hz' := limits (hmin z hz)
  have hb : (q-p).arg ≤ (z-p).arg := hle z (Finset.mem_erase.mpr ⟨e,hz⟩)
  have hc : c.arg = -(q-p).arg := (Complex.arg_inv _).trans (ite_eq_right ha.2.ne)
  have hu : c.arg + (z-p).arg ∈ Set.Ioc (-π) π := by
    constructor <;> linarith [Real.pi_pos,ha.1,hz'.2]
  rw [← sub_nonneg, ← Complex.sub_im, ← mul_sub, ← Complex.arg_nonneg_iff,
    Complex.arg_mul (inv_ne_zero hd) (sub_ne_zero.mpr e) hu,hc]
  linarith only [hb]

/-- Label a configuration by height, with a positive horizontal first edge. -/
public theorem ordered {N : ℕ} (hN : 1 < N) (S : Finset ℂ) (hs : S.card = N) :
    ∃ (c : ℂ) (z : ℕ → ℂ), c ≠ 0 ∧ (∀ i, i < N → z i ∈ S) ∧
      (c * (z 1 - z 0)).arg = 0 ∧
      ∀ i j, i < j → j < N → z i ≠ z j ∧ (c * (z j - z i)).arg ∈ Set.Ico 0 π := by
  classical
  obtain ⟨c,hc,p,hp,q,hq,hqp,hheight,hmin⟩ := support S (by omega)
  let _ : LinearOrder ℂ := LinearOrder.lift' (fun z => key (c*z))
    (key_inj.comp (mul_right_injective₀ hc))
  let f := S.orderEmbOfFin hs
  let z (i : ℕ) := if h : i < N then f ⟨i,h⟩ else p
  have mem (i : ℕ) (hi : i < N) : z i ∈ S := by
    rw [show z i = f ⟨i,hi⟩ from dite_eq_left hi]
    exact S.orderEmbOfFin_mem hs _
  have mono (i j : ℕ) (hi : i < j) (hj : j < N) : z i < z j := by
    simp only [z,dite_eq_left hj,dite_eq_left (hi.trans hj)]
    exact f.strictMono (Fin.mk_lt_mk.mpr hi)
  refine ⟨c,z,hc,mem,?_,?_⟩
  · have exists_index (w : ℂ) (hw : w ∈ S) : ∃ i : Fin N, f i = w :=
      (show w ∈ Set.range f by rw [show Set.range f = ↑S from S.range_orderEmbOfFin hs]; exact hw)
    obtain ⟨a,ha⟩ := exists_index p hp
    obtain ⟨b,hb⟩ := exists_index q hq
    have e : a ≠ b := fun he => hqp (hb.symm.trans ((congrArg f he.symm).trans ha))
    have hm : (c*z 1).im ≤ (c*p).im := by
      have bound (u : Fin N) (hu : 1 ≤ u.val) : (c*z 1).im ≤ (c*f u).im := by
        have k : key (c*z 1) ≤ key (c * f u) := by
          change z 1 ≤ f u
          rw [show z 1 = f ⟨1,hN⟩ from dite_eq_left hN]
          exact f.monotone (Fin.mk_le_mk.mpr hu)
        exact (Prod.Lex.toLex_le_toLex'.mp k).1
      rcases lt_or_gt_of_ne e with hl|hl
      · rw [← hheight,← hb]
        exact bound b (Nat.succ_le_of_lt (Nat.zero_le a.val |>.trans_lt hl))
      · rw [← ha]
        exact bound a (Nat.succ_le_of_lt (Nat.zero_le b.val |>.trans_lt hl))
    have k : key (c*z 0) ≤ key (c*z 1) := (mono 0 1 (by decide) hN).le
    have e₀ : (c*z 0).im = (c*z 1).im := le_antisymm
      (Prod.Lex.toLex_le_toLex'.mp k).1 (hm.trans (hmin _ (mem 0 (by omega))))
    rw [mul_sub,Complex.arg_eq_zero_iff,Complex.sub_im,Complex.sub_re]
    exact ⟨sub_nonneg.mpr ((Prod.Lex.toLex_le_toLex'.mp k).2 e₀),sub_eq_zero.mpr e₀.symm⟩
  · intro i j hi hj
    have k := mono i j hi hj
    exact ⟨k.ne,by rw [mul_sub]; exact limits k.le⟩

end Minimax
