import TongWorld.RootMinimum

/-! # The rounded denominator on 36 labels at modulus 13 -/

namespace TongWorld.ArithmeticCuts

/-- The scale has square 25/24, so its middle-branch prediction is seven. -/
theorem example_budget : manyBudget 13 1 36 (rootTolerance 5) = 7 := by
  have hlo : 6 < manyBudget 13 1 36 (rootTolerance 5) :=
    (root_scale (d := 5) (K := 12) (p := 13) le_rfl (by decide) (by decide)
      (by decide)).2.2.2.2.1
  refine le_antisymm ?_ hlo
  let u := Real.sqrt ((1:ℝ)/36) / rootTolerance 5
  have hsq : u^2 = 25/24 := by
    unfold u rootTolerance
    rw [div_pow, Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hu : u ≤ 7/6 := by nlinarith only [hsq, sq_nonneg (u-7/6)]
  unfold manyBudget
  refine max_le (by decide) (Nat.ceil_le.mpr ?_)
  push_cast
  change 13*u/(u+1) ≤ 7
  have hu0 : 0 < u := by unfold u rootTolerance; positivity
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hu]

end TongWorld.ArithmeticCuts
