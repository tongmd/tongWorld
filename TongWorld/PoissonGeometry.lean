import Mathlib

/-! # Exact Poisson count moments and the higher-dimensional slice integral -/
namespace TongWorld
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

private theorem poisson_step (r : ℝ≥0) (n : ℕ) :
    (n+1 : ℝ)*poissonPMFReal r (n+1) = (r : ℝ)*poissonPMFReal r n := by
  dsimp [poissonPMFReal]
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hn : (n+1 : ℝ) ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  ring

private theorem poisson_first_hasSum (r : ℝ≥0) :
    HasSum (fun n : ℕ => (n : ℝ)*poissonPMFReal r n) (r : ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (poissonPMFRealSum r).mul_left (r : ℝ)
  simpa only [Nat.cast_add, Nat.cast_one, poisson_step, mul_one] using h

private theorem poisson_factorial_second_hasSum (r : ℝ≥0) :
    HasSum (fun n : ℕ => ((n : ℝ)*((n : ℝ)-1))*poissonPMFReal r n) ((r : ℝ)^2) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have he (n : ℕ) : (((n+1 : ℕ) : ℝ)*(((n+1 : ℕ) : ℝ)-1))*poissonPMFReal r (n+1) =
      (r : ℝ)*((n : ℝ)*poissonPMFReal r n) := by
    push_cast
    have h := poisson_step r n
    nlinarith [congrArg (fun x : ℝ => (n : ℝ)*x) h]
  simp_rw [he]
  convert (poisson_first_hasSum r).mul_left (r : ℝ) using 1; ring

private theorem poisson_second_hasSum (r : ℝ≥0) :
    HasSum (fun n : ℕ => (n : ℝ)^2*poissonPMFReal r n) ((r : ℝ)^2+r) := by
  convert (poisson_factorial_second_hasSum r).add (poisson_first_hasSum r) using 1
  funext n
  ring

private theorem poisson_integrable_of_weighted_summable (r : ℝ≥0) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n)
    (hs : Summable (fun n => poissonPMFReal r n*f n)) :
    Integrable f (poissonMeasure r) := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf), lintegral_countable']
  have he (n : ℕ) : ENNReal.ofReal (f n)*poissonMeasure r {n} =
      ENNReal.ofReal (poissonPMFReal r n*f n) := by
    rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
    change ENNReal.ofReal (f n)*ENNReal.ofReal (poissonPMFReal r n) = _
    rw [← ENNReal.ofReal_mul (hf n), mul_comm]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg poissonPMFReal_nonneg (hf n)) hs]
  exact ENNReal.ofReal_lt_top

private theorem poisson_integral_eq_weighted_sum (r : ℝ≥0) (f : ℕ → ℝ)
    (hf : Integrable f (poissonMeasure r)) :
    (∫ n, f n ∂poissonMeasure r) = ∑' n, poissonPMFReal r n*f n := by
  rw [poissonMeasure, PMF.integral_eq_tsum _ _ hf]
  apply tsum_congr
  intro n
  change (ENNReal.ofReal (poissonPMFReal r n)).toReal*f n = poissonPMFReal r n*f n
  rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg]

/-- The actual Poisson probability measure has expectation equal to its rate,
including the zero-rate distribution. Integrability is proved from its series. -/
theorem poisson_count_expectation (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = r := by
  have hs : HasSum (fun n : ℕ => poissonPMFReal r n*(n : ℝ)) (r : ℝ) := by
    simpa only [mul_comm] using poisson_first_hasSum r
  have hi := poisson_integrable_of_weighted_summable r (fun n : ℕ => (n : ℝ))
    (fun _ => Nat.cast_nonneg _) hs.summable
  rw [poisson_integral_eq_weighted_sum r _ hi]
  exact hs.tsum_eq

/-- The second moment is finite and equals rate squared plus rate. -/
theorem poisson_count_second_moment (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)^2) (poissonMeasure r) ∧
      (∫ n : ℕ, (n : ℝ)^2 ∂poissonMeasure r) = (r : ℝ)^2+r := by
  have hs : HasSum (fun n : ℕ => poissonPMFReal r n*(n : ℝ)^2) ((r : ℝ)^2+r) := by
    simpa only [mul_comm] using poisson_second_hasSum r
  have hi := poisson_integrable_of_weighted_summable r (fun n : ℕ => (n : ℝ)^2)
    (fun _ => sq_nonneg _) hs.summable
  refine ⟨hi, ?_⟩
  rw [poisson_integral_eq_weighted_sum r _ hi]
  exact hs.tsum_eq

/-- The actual Mathlib variance of a Poisson count equals its rate. -/
theorem poisson_count_variance (r : ℝ≥0) :
    ProbabilityTheory.variance (fun n : ℕ => (n : ℝ)) (poissonMeasure r) = r := by
  have hm : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
      (poisson_count_second_moment r).1
  rw [ProbabilityTheory.variance_def' hm]
  change (∫ n : ℕ, (n : ℝ)^2 ∂poissonMeasure r) -
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r)^2 = r
  rw [(poisson_count_second_moment r).2, poisson_count_expectation]
  ring

/-- Evaluation of the actual radius-slice integral in every natural spatial
dimension. Geometric identification of the slices is a separate measure lemma. -/
theorem minkowski_diamond_slice_integral (d : ℕ) (s v : ℝ) :
    2*v*(∫ r in (0 : ℝ)..s/2, r^d) = v*s^(d+1)/((d+1 : ℝ)*2^d) := by
  rw [integral_pow]
  have hd : (d+1 : ℝ) ≠ 0 := by positivity
  simp only [zero_pow (Nat.succ_ne_zero d), sub_zero, div_pow, pow_succ]
  field_simp
  ring

end TongWorld
