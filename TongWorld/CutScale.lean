import TongWorld.CutPrecision
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scale for the coprime factors of a cut denominator

With s residual coordinates and rank budget R, each nonzero residual
uses min R s factors. The scale is chosen to saturate the energy budget.
-/

namespace TongWorld.ArithmeticCuts
open Filter Topology

noncomputable def cutScale (s R : ℕ) (ε : ℝ) : ℝ :=
  (Real.sqrt ((s : ℝ) / (s + R : ℝ)) / ε) ^ ((↑(min R s) : ℝ)⁻¹)

theorem cutScale_spec {s R : ℕ} {ε : ℝ} (hs : 0 < s) (hr : 0 < R) (he : 0 < ε) :
    (cutScale s R ε ^ min R s)^2 * ε^2 * ((s : ℝ) + R) = s := by
  rw [cutScale, Real.rpow_inv_natCast_pow (by positivity) (ne_of_gt (lt_min hr hs)),
    div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity),
    div_mul_cancel₀ _ (by positivity)]

theorem cutScale_tendsto {s R : ℕ} (hs : 0 < s) (hr : 0 < R) (ε : ℕ → ℝ)
    (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < ε n) :
    Tendsto (fun n => cutScale s R (ε n)) atTop atTop := by
  have h : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ he hp
  have hx : 0 < Real.sqrt ((s : ℝ) / (s + R : ℝ)) := by positivity
  have hm : 0 < min R s := lt_min hr hs
  have hy : 0 < (↑(min R s) : ℝ)⁻¹ := by positivity
  simp only [cutScale, div_eq_mul_inv] at hx ⊢
  exact (tendsto_rpow_atTop hy).comp (h.inv_tendsto_nhdsGT_zero.const_mul_atTop hx)

theorem cutScale_pow {s R : ℕ} {ε : ℝ} (hs : 0 < s) (hr : 0 < R) (he : 0 < ε) :
    cutScale s R ε ^ s =
      (Real.sqrt ((s : ℝ) / (s + R : ℝ)) / ε) ^ (max 1 ((s : ℝ) / R)) := by
  rw [cutScale, ← Real.rpow_mul_natCast (by positivity)]
  congr 1
  rcases le_total R s with h | h
  · rw [min_eq_left h, max_eq_right ((one_le_div (by positivity)).mpr (by exact_mod_cast h)),
      div_eq_mul_inv, mul_comm]
  · rw [min_eq_right h, max_eq_left ((div_le_one (by positivity)).mpr (by exact_mod_cast h)),
      inv_mul_cancel₀ (by positivity)]

end TongWorld.ArithmeticCuts
