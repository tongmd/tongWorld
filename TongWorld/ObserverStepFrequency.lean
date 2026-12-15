import TongWorld.ObserverStep
import TongWorld.ObserverFubini
import Mathlib.Probability.Variance
import Mathlib.Algebra.Order.Chebyshev

/-!
# Total frequency error under independent sampling

Each type has an unbiased empirical frequency with the exact Bernoulli
variance divided by the sample size. Summing the variances before applying
Cauchy–Schwarz gives a uniform bound on the expected L¹ error.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology
namespace TongWorld.ObserverExtension

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]

/-- Total absolute discrepancy between population and sample frequencies. -/
def freqError (I : Type*) [Fintype I] (μ : Measure Ω) (f : Ω → A) (x : I → Ω) : ℝ :=
  ∑ a, |μ.real {ω | f ω = a} - freq (fun i => f (x i)) a|

theorem typeProbability_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → A)
    (hf : ∀ a, MeasurableSet {ω | f ω = a}) : (∑ a, μ.real {ω | f ω = a}) = 1 := by
  change (∑ a, μ.real (f ⁻¹' {a})) = 1
  rw [sum_measureReal_preimage_singleton Finset.univ (fun a _ => hf a)]
  simp

variable (I : Type*) [Fintype I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → A) (hf : ∀ a, MeasurableSet {ω | f ω = a})

omit [Fintype A] in
private theorem coord_indep : iIndepFun (fun i : I => fun x : I → Ω => x i) (samples μ I) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)]
  change (samples μ I).map id = _
  rw [Measure.map_id]
  exact congrArg Measure.pi (funext fun i => (iid_coordinate μ i).map_eq.symm)

include hf

omit [Fintype A] in
private theorem pulse_mem (a : A) (i : I) :
    MemLp (fun x : I → Ω => if f (x i) = a then (1:ℝ) else 0) 2 (samples μ I) := by
  have hm : Measurable (fun ω => if f ω = a then (1:ℝ) else 0) :=
    Measurable.ite (hf a) measurable_const measurable_const
  apply MemLp.of_bound (hm.comp (measurable_pi_apply i)).aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by simp only [Function.comp_apply]; split <;> norm_num

omit [Fintype A] in
private theorem freq_deviation_mem (a : A) :
    MemLp (fun x : I → Ω => |μ.real {ω | f ω = a} - freq (fun i => f (x i)) a|)
      2 (samples μ I) := by
  have h : MemLp (fun x : I → Ω => freq (fun i => f (x i)) a) 2 (samples μ I) := by
    simpa only [freq, div_eq_inv_mul] using
      (memLp_finset_sum Finset.univ (fun i _ => pulse_mem I μ f hf a i)).const_mul
        (Fintype.card I : ℝ)⁻¹
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    ((memLp_const (μ.real {ω | f ω = a})).sub h).norm

theorem freqError_integrable :
    Integrable (freqError I μ f) (samples μ I) :=
  integrable_finset_sum _ fun a _ => (freq_deviation_mem I μ f hf a).integrable one_le_two

variable [Nonempty I]

omit [Fintype A] in
/-- Exact first two moments of one empirical type frequency. -/
theorem freq_moments (a : A) :
    let p := μ.real {ω | f ω = a}
    let Y := fun x : I → Ω => freq (fun i => f (x i)) a
    (∫ x, Y x ∂samples μ I) = p ∧
      variance Y (samples μ I) = (p - p^2) / Fintype.card I := by
  let p := μ.real {ω | f ω = a}
  let g (ω : Ω) := if f ω = a then (1:ℝ) else 0
  let X (i : I) (x : I → Ω) := g (x i)
  have hm : Measurable g := Measurable.ite (hf a) measurable_const measurable_const
  have hg : g = {ω | f ω = a}.indicator (1 : Ω → ℝ) := by
    funext x
    simp [g, Set.indicator]
  have hi : Integrable g μ := by
    rw [hg]
    exact (integrable_const (1:ℝ)).indicator (hf a)
  have h₁ (i : I) : (∫ x, X i x ∂samples μ I) = p :=
    (integrated_sample (iid_coordinate μ i) hi).trans (by rw [hg, integral_indicator_one (hf a)])
  have hx (i) : MemLp (X i) 2 (samples μ I) := pulse_mem I μ f hf a i
  have h₂ (i) : variance (X i) (samples μ I) = p - p^2 := by
    rw [variance_def' (hx i)]
    have hh : X i ^ 2 = X i := by
      funext x
      simp only [Pi.pow_apply, X, g]
      split <;> norm_num
    rw [hh, h₁]
  have hsum := IndepFun.variance_sum (s := Finset.univ) (X := X)
    (fun i _ => hx i) (fun i _ j _ hij => ((coord_indep I μ).indepFun hij).comp hm hm)
  have hd : (Fintype.card I:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hy : (fun x : I → Ω => freq (fun i => f (x i)) a) =
      fun x => (Fintype.card I : ℝ)⁻¹ * ∑ i, X i x := by
    funext x
    exact div_eq_inv_mul _ _
  dsimp only
  rw [hy, integral_const_mul, integral_finset_sum _ (fun i _ => (hx i).integrable one_le_two),
    variance_mul, show (fun x => ∑ i, X i x) = ∑ i, X i by ext; simp, hsum]
  simp only [h₁, h₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change _ = p ∧ _ = (p - p^2) / _
  constructor <;> field_simp
  ring

omit [Fintype A] in
private theorem coord_error_sq (a : A) :
    let p := μ.real {ω | f ω = a}
    (∫ x, |p - freq (fun i => f (x i)) a| ∂samples μ I)^2 ≤
      (p - p^2) / Fintype.card I := by
  let p := μ.real {ω | f ω = a}
  let Y (x : I → Ω) := freq (fun i => f (x i)) a
  let Z (x : I → Ω) := |p - Y x|
  obtain ⟨hmean,hvar⟩ := freq_moments I μ f hf a
  have hmeas : Measurable Y := by
    refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
    have hm : Measurable (fun ω => if f ω = a then (1:ℝ) else 0) :=
      Measurable.ite (hf a) measurable_const measurable_const
    exact hm.comp (measurable_pi_apply i)
  have h := variance_nonneg Z (samples μ I)
  have hz : MemLp Z 2 (samples μ I) := freq_deviation_mem I μ f hf a
  rw [variance_def' hz] at h
  change (∫ x, Z x ∂samples μ I)^2 ≤ (p - p^2) / Fintype.card I
  refine (sub_nonneg.mp h).trans_eq ?_
  change variance Y (samples μ I) = (p - p^2) / Fintype.card I at hvar
  change (∫ x, Y x ∂samples μ I) = p at hmean
  rw [← hvar, variance_eq_integral hmeas.aemeasurable, hmean]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.pow_apply, Z, sq_abs]
  ring

/-- For a finite alphabet the expected total absolute discrepancy is bounded
by the square root of (alphabet size minus one) divided by sample size. -/
theorem freqError_bound :
    (∫ x, freqError I μ f x ∂samples μ I) ≤
      Real.sqrt (((Fintype.card A:ℝ) - 1) / Fintype.card I) := by
  let p (a : A) := μ.real {ω | f ω = a}
  let z (a : A) := ∫ x, |p a - freq (fun i => f (x i)) a| ∂samples μ I
  have hz : (∫ x, freqError I μ f x ∂samples μ I) = ∑ a, z a :=
    integral_finset_sum _ (fun a _ => (freq_deviation_mem I μ f hf a).integrable one_le_two)
  have hp : ∑ a, p a = 1 := typeProbability_sum μ f hf
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := p)
  rw [hp, one_pow, Finset.card_univ] at hcs
  rw [hz]
  apply Real.le_sqrt_of_sq_le
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := z)).trans ?_
  rw [Finset.card_univ]
  have hsum : (∑ a, z a ^ 2) ≤ ∑ a, (p a - p a^2) / Fintype.card I :=
    Finset.sum_le_sum fun a _ => coord_error_sq I μ f hf a
  refine (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (Fintype.card A))).trans ?_
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hp, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hcs]) (Nat.cast_nonneg _)

/-- The expected L¹ frequency error of independent draws vanishes. -/
theorem freqError_limit :
    Tendsto (fun n : ℕ => ∫ x, freqError (Fin n) μ f x ∂samples μ (Fin n))
      atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat ((Fintype.card A:ℝ) - 1)).sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n =>
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  letI : NeZero n := ⟨hn.ne'⟩
  simpa only [Fintype.card_fin] using freqError_bound (Fin n) μ f hf

end TongWorld.ObserverExtension
end
