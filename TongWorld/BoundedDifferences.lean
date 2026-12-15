import TongWorld.BoundedDifferencesScalar
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounded differences on products of arbitrary probability spaces

Induction eliminates one coordinate by integration. Replacing that coordinate
by a fresh sample preserves the entire product law, and the partial mean has
the same oscillation bounds on the remaining coordinates.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped Classical NNReal

namespace TongWorld.ObserverExtension

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
variable (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]

/-- Refreshing one coordinate leaves the product measure unchanged. -/
private theorem refresh_preserving (i : I) :
    MeasurePreserving (fun p : (I → Ω) × Ω => update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update', (Measure.pi_eq ?_).symm⟩
  intro s hs
  have he : (fun p : (I → Ω) × Ω => update p.1 i p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (update s i Set.univ)) ×ˢ s i := by
    ext p
    change (∀ j ∈ (Set.univ : Set I), update p.1 i p.2 j ∈ s j) ↔
      (∀ j ∈ (Set.univ : Set I), p.1 j ∈ update s i Set.univ j) ∧ p.2 ∈ s i
    constructor
    · intro h
      refine ⟨fun j hj => ?_, by simpa using h i (Set.mem_univ _)⟩
      by_cases e : j = i
      · subst j; simp
      · simpa [e] using h j hj
    · rintro ⟨h,hi⟩ j hj
      by_cases e : j = i
      · subst j; simpa using hi
      · simpa [e] using h j hj
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), he,
    Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ (fun j => μ j (s j)) (Finset.mem_univ i)]
  simp only [update_self, measure_univ, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]

private theorem refresh_integral (i : I) {F : (I → Ω) → ℝ} (hF : Integrable F (Measure.pi μ)) :
    (∫ x, ∫ y, F (update x i y) ∂μ i ∂Measure.pi μ) = ∫ z, F z ∂Measure.pi μ := by
  let u := fun p : (I → Ω) × Ω => update p.1 i p.2
  have h := refresh_preserving μ i
  have hi : Integrable (F ∘ u) ((Measure.pi μ).prod (μ i)) :=
    (h.integrable_comp hF.aestronglyMeasurable).mpr hF
  refine (integral_prod (F ∘ u) hi).symm.trans ?_
  have hm : AEStronglyMeasurable F (Measure.map u ((Measure.pi μ).prod (μ i))) :=
    (show Measure.map u ((Measure.pi μ).prod (μ i)) = Measure.pi μ from h.map_eq).symm ▸
      hF.aestronglyMeasurable
  exact (integral_map h.measurable.aemeasurable hm).symm.trans
    (congrArg (fun ν => ∫ z, F z ∂ν) h.map_eq)

private theorem bounded_int {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {f : X → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) : Integrable f ν :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

private theorem bounded_mean {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {f : X → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂ν| ≤ B := by
  have hn : ∀ᵐ x ∂ν, ‖f x‖ ≤ B :=
    Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hn

private theorem centered_exp_int {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {f : X → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (t a : ℝ) :
    Integrable (fun x => Real.exp (t * (f x - a))) ν := by
  refine bounded_int (B := Real.exp (|t| * (B + |a|))) (by fun_prop) fun x => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add_right (hb _) _)) (abs_nonneg _)

private theorem marginal_mgf
    (c : I → ℝ) (t B : ℝ) (S : Finset I) (F : (I → Ω) → ℝ)
    (hF : Measurable F) (hB : ∀ x, |F x| ≤ B)
    (hc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |F x - F y| ≤ c i)
    (hd : ∀ x y, (∀ i ∈ S, x i = y i) → F x = F y) :
    (∫ x, Real.exp (t * (F x - ∫ z, F z ∂Measure.pi μ)) ∂Measure.pi μ) ≤
      Real.exp ((∑ j ∈ S, c j ^ 2) * t ^ 2 / 8) := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have he (x : I → Ω) : (∫ z, F z ∂Measure.pi μ) = F x := by
      calc
        _ = ∫ _ : I → Ω, F x ∂Measure.pi μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun z => hd z x (by simp))
        _ = F x := by simp
    have hz (x : I → Ω) : Real.exp (t * (F x - ∫ z, F z ∂Measure.pi μ)) = 1 := by
      rw [he x, sub_self, mul_zero, Real.exp_zero]
    simp [hz]
  | @insert i S hi ih =>
    let M (x : I → Ω) := ∫ y, F (update x i y) ∂μ i
    have hm : Measurable M := by
      have hf : Measurable (fun p : (I → Ω) × Ω => F (update p.1 i p.2)) :=
        hF.comp measurable_update'
      exact hf.stronglyMeasurable.integral_prod_right'.measurable
    have hb (x : I → Ω) : |M x| ≤ B :=
      bounded_mean (μ i) (fun y => hB (update x i y))
    have hmF (x : I → Ω) : Measurable (fun y => F (update x i y)) := hF.comp (measurable_update x)
    have hiF (x : I → Ω) : Integrable (fun y => F (update x i y)) (μ i) :=
      bounded_int (hmF x) (fun y => hB _)
    have hmc (j : I) (x y : I → Ω) (h : ∀ k, k ≠ j → x k = y k) : |M x - M y| ≤ c j := by
      unfold M
      rw [← integral_sub (hiF x) (hiF y)]
      refine bounded_mean _ fun z => hc j _ _ fun k hk => ?_
      by_cases hki : k = i
      · subst k; simp
      · simp [hki, h k hk]
    have hmd (x y : I → Ω) (h : ∀ j ∈ S, x j = y j) : M x = M y := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => hd _ _ fun j hj => ?_)
      by_cases hji : j = i
      · subst j; simp
      · simp [hji, h j ((Finset.mem_insert.mp hj).resolve_left hji)]
    have hiM := ih M hm hb hmc hmd
    have hmean : (∫ z, M z ∂Measure.pi μ) = ∫ z, F z ∂Measure.pi μ :=
      refresh_integral μ i (bounded_int hF hB)
    rw [hmean] at hiM
    let a := ∫ z, F z ∂Measure.pi μ
    let q (x : I → Ω) := Real.exp (t * (F x - a))
    let p (x : I → Ω) := Real.exp (t * (M x - a))
    let C := Real.exp (c i ^ 2 * t ^ 2 / 8)
    have hloc (x : I → Ω) : (∫ y, q (update x i y) ∂μ i) ≤ C * p x := by
      have hosc (y z : Ω) : |F (update x i y) - F (update x i z)| ≤ c i :=
        hc i _ _ (fun j hj => by simp [hj])
      have hmg := oscillation_mgf (μ i) _ (hmF x) hosc t
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hmg (Real.exp_pos (t * (M x - a))).le)
      rw [← integral_mul_const]
      apply le_of_eq
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change Real.exp (t * (F (update x i y) - a)) =
        Real.exp (t * (F (update x i y) - M x)) * Real.exp (t * (M x - a))
      rw [← Real.exp_add]
      congr 1
      ring
    have hq : Integrable q (Measure.pi μ) := centered_exp_int _ hF hB _ _
    have hp : Integrable p (Measure.pi μ) := centered_exp_int _ hm hb _ _
    have hiq := ((refresh_preserving μ i).integrable_comp hq.aestronglyMeasurable).mpr hq
    calc
      _ = ∫ x, ∫ y, q (update x i y) ∂μ i ∂Measure.pi μ := (refresh_integral μ i hq).symm
      _ ≤ ∫ x, C * p x ∂Measure.pi μ :=
        integral_mono hiq.integral_prod_left (hp.const_mul C) hloc
      _ = C * ∫ x, p x ∂Measure.pi μ := integral_const_mul _ _
      _ ≤ C * Real.exp ((∑ j ∈ S, c j ^ 2) * t ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hiM (Real.exp_pos _).le
      _ = _ := by
        unfold C
        rw [← Real.exp_add, Finset.sum_insert hi]
        congr 1
        ring

/-- McDiarmid's upper tail for a bounded measurable function of independent
coordinates. The coordinate spaces need not be finite or discrete. -/
theorem bounded_differences_upper (F : (I → Ω) → ℝ) (c : I → ℝ)
    (hF : Measurable F) (hB : ∃ B : ℝ, ∀ x, |F x| ≤ B)
    (hc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |F x - F y| ≤ c i)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi μ).real {x | ε ≤ F x - ∫ z, F z ∂Measure.pi μ} ≤
      Real.exp (-2 * ε^2 / (∑ i, c i^2)) := by
  obtain ⟨B,hb⟩ := hB
  let V : ℝ≥0 := ⟨(∑ i, c i^2) / 4, by positivity⟩
  let X (x : I → Ω) : ℝ := F x - ∫ z, F z ∂Measure.pi μ
  have hX : HasSubgaussianMGF X V (Measure.pi μ) := by
    refine ⟨(fun t => centered_exp_int _ hF hb t _), fun t => ?_⟩
    refine (marginal_mgf μ c t B Finset.univ F hF hb hc
      (fun x y h => congrArg F (funext fun i => h i (Finset.mem_univ _)))).trans_eq ?_
    congr 1
    change _ = ((∑ i, c i^2) / 4) * t ^ 2 / 2
    ring
  refine (hX.measure_ge_le hε.le).trans_eq ?_
  congr 1
  change -ε ^ 2 / (2 * ((∑ i, c i^2) / 4)) = _
  rw [← mul_div_assoc, div_div_eq_mul_div]
  ring

/-- McDiarmid's lower tail with the same constants. -/
theorem bounded_differences_lower (F : (I → Ω) → ℝ) (c : I → ℝ)
    (hF : Measurable F) (hB : ∃ B : ℝ, ∀ x, |F x| ≤ B)
    (hc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |F x - F y| ≤ c i)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi μ).real {x | ε ≤ (∫ z, F z ∂Measure.pi μ) - F x} ≤
      Real.exp (-2 * ε^2 / (∑ i, c i^2)) := by
  have hb : ∃ B : ℝ, ∀ x, |-F x| ≤ B := by simpa using hB
  have hn (i : I) (x y : I → Ω) (h : ∀ j, j ≠ i → x j = y j) :
      |-F x - -F y| ≤ c i := by
    rw [neg_sub_neg, abs_sub_comm]
    exact hc _ _ _ h
  simpa only [integral_neg, neg_sub_neg] using
    bounded_differences_upper μ (fun x => -F x) c hF.neg hb hn hε

end TongWorld.ObserverExtension
end
