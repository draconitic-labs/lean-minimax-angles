module

public import Erdos504Sendov.SendovBounds
public import Minimax.Geometry
public import Minimax.Nine
public import Minimax.Eleven
import Mathlib.Tactic

open Real Erdos504

namespace Minimax

public theorem nine : 5*π/7 ≤ minimaxAngle 9 := by
  have h := lower (by decide) (by decide) noNine
  norm_num at h
  linarith

public theorem eleven : 3*π/4 ≤ minimaxAngle 11 := by
  have h := lower (by decide) (by decide) noEleven
  norm_num at h
  linarith

/-- The entire fourth interval of Sendov's formula for the minimax angle. -/
public theorem sendov_four {N : ℕ} (h₁ : 8 < N) (h₂ : N ≤ 16) :
    minimaxAngle N = if 10 < N then 3*π/4 else 5*π/7 := by
  have he := sendov_of_lower_bounds (n := 4) (N := N) (by decide) h₁ h₂
    (by norm_num; linarith [nine]) (by norm_num; linarith [eleven])
  norm_num at he
  rw [he]
  split <;> ring

end Minimax
