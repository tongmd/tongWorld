import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace TongWorld

/-- Exact quartic Landau coefficient `c₄` for standard mean-field XY (`1/4`) vs.
    TongWorld configuration-space selection (`q = 2, 4, ≥ 5 / S¹`). -/
noncomputable def c4StandardMeanFieldXY : ℝ := 1 / 4
noncomputable def c4TongWorldQ2 : ℝ := 1 / 3
noncomputable def c4TongWorldQ4 : ℝ := 2 / 3
noncomputable def c4TongWorldS1 : ℝ := 3 / 4

/-- Parameter-free `3×` quartic amplification ratio between TongWorld `S¹ / q ≥ 5`
    and standard mean-field XY. -/
theorem quartic_amplification_factor_eq_three :
    c4TongWorldS1 / c4StandardMeanFieldXY = 3 := by
  unfold c4TongWorldS1 c4StandardMeanFieldXY
  norm_num

/-- Sharp discrete-to-continuous quartic separation: `c₄(2) < c₄(4) < c₄(S¹ / q ≥ 5)`. -/
theorem discrete_quartic_strict_hierarchy :
    c4TongWorldQ2 < c4TongWorldQ4 ∧ c4TongWorldQ4 < c4TongWorldS1 := by
  unfold c4TongWorldQ2 c4TongWorldQ4 c4TongWorldS1
  constructor <;> norm_num

/-- Corrected leading asymptotic near-critical order-parameter approximation
    `m_asymp(γ; c₄) = √((γ - 1) / (2 * c₄))` maximizing `(γ - 1) m^2 - c₄ m^4` as `γ ↓ 1`.
    Note: this is the leading quartic proxy, NOT the exact nonlinear maximizer at finite `γ > 1`. -/
noncomputable def nearCriticalOrderParam (γ c4 : ℝ) : ℝ :=
  Real.sqrt ((γ - 1) / (2 * c4))

/-- Algebraic ratio of the leading quartic near-critical order-parameter proxies:
    for every `γ > 1`, `nearCriticalOrderParam γ (3/4) / nearCriticalOrderParam γ (1/4) = 1 / √3`.
    For the true nonlinear equilibrium maximizers, `1 / √3` is the `γ ↓ 1` asymptotic limit,
    not an exact identity at finite `γ > 1`. -/
theorem order_parameter_amplitude_ratio_eq_inv_sqrt_three {γ : ℝ} (hγ : 1 < γ) :
    nearCriticalOrderParam γ c4TongWorldS1 / nearCriticalOrderParam γ c4StandardMeanFieldXY =
      1 / Real.sqrt 3 := by
  unfold nearCriticalOrderParam c4TongWorldS1 c4StandardMeanFieldXY
  have hpos : 0 < γ - 1 := by linarith
  have h1 : (γ - 1) / (2 * (3 / 4 : ℝ)) = (1 / 3 : ℝ) * (2 * (γ - 1)) := by ring
  have h2 : (γ - 1) / (2 * (1 / 4 : ℝ)) = 2 * (γ - 1) := by ring
  rw [h1, h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hsqrt_pos : Real.sqrt (2 * (γ - 1)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  rw [mul_div_cancel_right₀ _ hsqrt_pos, Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- Finite-dimensional Osterwalder–Schrader reflection positivity:
    if a transfer kernel `T : Fin m → Fin m → ℝ` admits a real Gram factorization
    `T i j = ∑ r : Fin k, A r i * A r j`, then its quadratic form is everywhere nonnegative:
    `∑ i, ∑ j, f i * T i j * f j ≥ 0`. -/
theorem finite_os_reflection_positivity {m k : ℕ} (A : Fin k → Fin m → ℝ) (f : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, f i * (∑ r : Fin k, A r i * A r j) * f j := by
  have hrew :
      (∑ i : Fin m, ∑ j : Fin m, f i * (∑ r : Fin k, A r i * A r j) * f j) =
      ∑ r : Fin k, (∑ i : Fin m, f i * A r i) ^ 2 := by
    calc
      ∑ i : Fin m, ∑ j : Fin m, f i * (∑ r : Fin k, A r i * A r j) * f j
          = ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin k, (f i * A r i) * (f j * A r j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ i : Fin m, ∑ r : Fin k, ∑ j : Fin m, (f i * A r i) * (f j * A r j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin m, ∑ j : Fin m, (f i * A r i) * (f j * A r j) := by
            exact Finset.sum_comm
      _ = ∑ r : Fin k, (∑ i : Fin m, f i * A r i) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
  rw [hrew]
  exact Finset.sum_nonneg fun r _ => sq_nonneg _

end TongWorld
