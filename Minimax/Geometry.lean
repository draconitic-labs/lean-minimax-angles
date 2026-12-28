module

public import Minimax.System
public import Erdos504Sendov.Bounds
import Minimax.Order
import Erdos504Sendov.Sectors
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic

/-!
# From the angular threshold to the order inequalities
-/

open Real Erdos504 EuclideanGeometry
namespace Minimax

private theorem direction {c x y : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (c*x).arg ∈ Set.Ico 0 π) (k : (c*y).arg ∈ Set.Ico 0 π) :
    InnerProductGeometry.angle x y = |(c*x).arg - (c*y).arg| := by
  have he : |(c*x).arg - (c*y).arg| ≤ π := by
    exact abs_le.mpr ⟨by linarith [h.1,k.2],by linarith [h.2,k.1]⟩
  rw [← Complex.angle_mul_left hc, ← angle_ray_eq_abs he]
  conv => lhs; arg 1; rw [polar (c*x)]
  conv => lhs; arg 2; rw [polar (c*y)]
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (norm_pos_iff.mpr (mul_ne_zero hc hx)),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (norm_pos_iff.mpr (mul_ne_zero hc hy))]

private theorem between {T : ℕ} {p r q : ℝ} (hp : p ≤ q)
    (a : 0 < |r-p| ∧ |r-p| < T-2) (b : 0 < |q-r| ∧ |q-r| < T-2)
    (c : 2 < |p-q|) (s : |r-p|+|q-r| = |p-q|) : Turn T p r q := by
  rw [abs_of_nonpos (sub_nonpos.mpr hp)] at c s
  have e : |r-p| = r-p := le_antisymm (by linarith [le_abs_self (q-r)]) (le_abs_self _)
  have f : |q-r| = q-r := le_antisymm (by linarith [le_abs_self (r-p)]) (le_abs_self _)
  rw [e] at a
  rw [f] at b
  constructor <;> unfold Arc <;> push_cast <;> linarith

private theorem triangle {c u v w : ℂ} {T : ℕ} {s : ℝ}
    (hc : c ≠ 0) (hs : 0 < s) (hsπ : s * π = T)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hp : (c*(v-u)).arg ∈ Set.Ico 0 π)
    (hr : (c*(w-u)).arg ∈ Set.Ico 0 π)
    (hq : (c*(w-v)).arg ∈ Set.Ico 0 π)
    (h₁ : 0 < s * angle w u v ∧ s * angle w u v < T-2)
    (h₂ : 0 < s * angle v w u ∧ s * angle v w u < T-2)
    (h₃ : s * angle u v w < T-2) :
    let p := s * (c*(v-u)).arg
    let r := s * (c*(w-u)).arg
    let q := s * (c*(w-v)).arg
    Turn T p r q ∨ Turn T q r p := by
  intro p r q
  have a : s * angle w u v = |r-p| := by
    change s * InnerProductGeometry.angle (w-u) (v-u) = _
    rw [direction hc (sub_ne_zero.mpr huw.symm) (sub_ne_zero.mpr huv.symm) hr hp]
    unfold r p
    rw [← mul_sub,abs_mul,abs_of_pos hs]
  have b : s * angle v w u = |q-r| := by
    change s * InnerProductGeometry.angle (v-w) (u-w) = _
    rw [← InnerProductGeometry.angle_neg_neg,neg_sub,neg_sub,
      direction hc (sub_ne_zero.mpr hvw.symm) (sub_ne_zero.mpr huw.symm) hq hr]
    unfold q r
    rw [← mul_sub,abs_mul,abs_of_pos hs]
  have d : s * angle u v w = T - |p-q| := by
    change s * InnerProductGeometry.angle (u-v) (w-v) = _
    rw [← neg_sub v u, InnerProductGeometry.angle_neg_left,
      direction hc (sub_ne_zero.mpr huv.symm) (sub_ne_zero.mpr hvw.symm) hp hq,
      mul_sub, hsπ]
    unfold p q
    rw [← mul_sub,abs_mul,abs_of_pos hs]
  have sum := congrArg (s * ·) (angle_add_angle_add_angle_eq_pi w huv.symm)
  simp only [mul_add,a,b,d,hsπ] at sum
  rw [a] at h₁
  rw [b] at h₂
  rw [d] at h₃
  rcases le_total p q with e|e
  · exact Or.inl (between e h₁ h₂ (by linarith) (by linarith))
  · rw [abs_sub_comm] at h₁ h₂
    rw [abs_sub_comm p q] at h₃
    rw [abs_sub_comm r p,abs_sub_comm q r,abs_sub_comm p q] at sum
    exact Or.inr (between e h₂ h₁ (by linarith) (by linarith))

/-- An obstruction in the system of strict inequalities implies the geometric lower bound. -/
public theorem lower {N T : ℕ} (hN : 1 < N) (hT : 2 ≤ T) (block : Diagram N T → False) :
    (1 - 2 / (T:ℝ)) * π ≤ minimaxAngle N := by
  classical
  have t : (2:ℝ) ≤ T := by exact_mod_cast hT
  have ht : 0 < (T:ℝ) := by linarith
  let s := (T:ℝ) / π
  have hs : 0 < s := div_pos ht Real.pi_pos
  have hsπ : s * π = T := div_mul_cancel₀ _ Real.pi_ne_zero
  let A := (1 - 2 / (T:ℝ)) * π
  have e : s * A = T-2 := by unfold A s; field_simp
  have hA : A < π := by
    apply (mul_lt_mul_iff_right₀ hs).mp
    rw [e,hsπ]
    linarith
  apply Admissible.le_minimaxAngle
  refine ⟨⟨?_,hA.le⟩,?_⟩
  · change 0 ≤ A
    exact nonneg_of_mul_nonneg_right (by rw [e]; linarith : 0 ≤ s*A) hs
  intro S hS
  by_contra! bad
  have small (x z y : ℂ) (hx : x ∈ S) (hz : z ∈ S) (hy : y ∈ S)
      (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y) :
      0 < s * angle x z y ∧ s * angle x z y < T-2 := by
    refine ⟨mul_pos hs ((angle_nonneg ..).lt_of_ne ?_),?_⟩
    · intro hz'
      rcases angle_eq_zero_iff_eq_and_ne_or_sbtw.mp hz'.symm with h|h|h
      · exact hxy h.1
      · exact (lt_of_lt_of_le (bad z hz x hx y hy hxz.symm hxy.symm hyz.symm)
          hA.le).ne h.angle₁₂₃_eq_pi
      · exact (lt_of_lt_of_le (bad z hz y hy x hx hyz.symm hxy hxz.symm)
          hA.le).ne h.angle₁₂₃_eq_pi
    · rw [← e]
      exact mul_lt_mul_of_pos_left (bad x hx z hz y hy hxz hyz hxy) hs
  obtain ⟨c,z,hc,mem,horiz,hord⟩ := ordered hN S hS
  let d := fun i j => if i < j ∧ j < N then s * (c * (z j - z i)).arg else 0
  have bounds (i j : ℕ) : 0 ≤ d i j ∧ d i j < T := by
    unfold d
    split
    · rename_i h
      obtain ⟨hl,hu⟩ := (hord i j h.1 h.2).2
      exact ⟨mul_nonneg hs.le hl, hsπ ▸ (mul_lt_mul_of_pos_left hu hs)⟩
    · exact ⟨le_rfl,ht⟩
  apply block
  refine ⟨d,?_,?_,?_⟩
  · intro i j k l
    unfold Arc
    push_cast
    linarith [(bounds i j).2,(bounds k l).1]
  · intro i j
    simpa [d,horiz,hN] using (bounds i j).1
  · intro i j k hij hjk hk
    obtain ⟨h₁,hp⟩ := hord i j hij (hjk.trans hk)
    obtain ⟨h₂,hq⟩ := hord j k hjk hk
    obtain ⟨h₃,hr⟩ := hord i k (hij.trans hjk) hk
    have hi := mem i (hij.trans (hjk.trans hk))
    have hj := mem j (hjk.trans hk)
    have hm := mem k hk
    simp only [d,ite_eq_left (And.intro hij (hjk.trans hk)),
      ite_eq_left (And.intro (hij.trans hjk) hk),ite_eq_left (And.intro hjk hk)]
    exact triangle hc hs hsπ h₁ h₂ h₃ hp hr hq
      (small _ _ _ hm hi hj h₃.symm h₁.symm h₂.symm)
      (small _ _ _ hj hm hi h₂ h₃ h₁.symm)
      (small _ _ _ hi hj hm h₁ h₂.symm h₃).2

end Minimax
