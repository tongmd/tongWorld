import TongWorld.ObserverCellRisk

/-! # Optimizing with independent cell noise

For fixed row and column inputs, the empirical optimum has expectation
at most the optimum for the cell means. In the other direction a finite
union bound over codes controls the advantage of fitting the cell noise.
-/

noncomputable section
open scoped Classical
open MeasureTheory
namespace TongWorld.ObserverExtension

variable {I J Ω Y D : Type*}

/-- A lower-tail bound controls how much a nonnegative statistic's
expectation can fall below a benchmark of at most one. -/
theorem le_integral_add_of_lower_tail [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ) (hm : Measurable F) (hi : Integrable F μ)
    (hF : ∀ x, 0 ≤ F x) {A t p : ℝ} (hA : A ≤ 1) (ht : 0 ≤ t)
    (hp : μ.real {x | t ≤ A - F x} ≤ p) :
    A ≤ (∫ x, F x ∂μ) + t + p := by
  let S := {x | t ≤ A - F x}
  have hS : MeasurableSet S := measurableSet_le measurable_const (measurable_const.sub hm)
  have hI : Integrable (S.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  have hFt : Integrable (fun x => F x + t) μ := hi.add (integrable_const t)
  calc
    A = ∫ _ : Ω, A ∂μ := by simp
    _ ≤ ∫ x, (F x + t) + S.indicator 1 x ∂μ := by
      refine integral_mono (integrable_const A) (hFt.add hI) fun x => ?_
      change A ≤ (F x + t) + S.indicator 1 x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        linarith [hF x]
      · rw [Set.indicator_of_not_mem hx, add_zero]
        change ¬ t ≤ A - F x at hx
        linarith
    _ = (∫ x, F x ∂μ) + t + μ.real S := by
      rw [integral_add hFt hI, integral_indicator_one hS]
      change (∫ x, F x + t ∂μ) + _ = _
      rw [integral_add hi (integrable_const t)]
      simp
    _ ≤ _ := add_le_add_left hp _

variable [Fintype I] [Fintype J]

def codeEquiv (I J K D : Type*) : Code I J K D ≃ ((J → K) × (I → K → D)) where
  toFun q := (q.label, q.table)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

local instance {K : Type*} [Fintype K] [Fintype D] : Fintype (Code I J K D) :=
  Fintype.ofEquiv _ (codeEquiv I J K D).symm

theorem card_code (I J K D : Type*) [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    [Fintype (Code I J K D)] :
    Fintype.card (Code I J K D) =
      Fintype.card K ^ Fintype.card J * Fintype.card D ^ (Fintype.card I * Fintype.card K) := by
  rw [Fintype.card_congr (codeEquiv I J K D), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fun, ← pow_mul, Nat.mul_comm (Fintype.card K)]

/-- For finite code sets no global lower bound on the loss function is needed. -/
theorem optimum_le_of_finite {K : Type*} [Fintype K] [Fintype D]
    (loss : Y → D → ℝ) (X : I → J → Y) (q : Code I J K D) :
    optimum loss X K ≤ risk loss X q :=
  csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self q)

theorem optimum_attained [Fintype D] [Nonempty D] (loss : Y → D → ℝ) (X : I → J → Y)
    (K : Type*) [Fintype K] [Nonempty K] :
    ∃ q : Code I J K D, optimum loss X K = risk loss X q := by
  letI : Nonempty (Code I J K D) := ⟨⟨fun _ => Classical.arbitrary K,
    fun _ _ => Classical.arbitrary D⟩⟩
  obtain ⟨q,_,hq⟩ := Finset.exists_min_image Finset.univ (risk (K := K) loss X)
    Finset.univ_nonempty
  exact ⟨q, (optimum_le_of_finite loss X q).antisymm
    (le_optimum loss X fun q' => hq q' (Finset.mem_univ _))⟩

variable [MeasurableSpace Ω] [MeasurableSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (loss : Y → D → ℝ) (K : Type*) [Fintype K] (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (u : I → Ω) (v : J → Ω)

include hW hm in
theorem cellOptimum_measurable [Countable D] :
    Measurable (fun e : I × J → Ω => optimum loss (fun i j => W (u i) (v j) (e (i,j))) K) := by
  letI : Countable (Code I J K D) := (codeEquiv I J K D).injective.countable
  change Measurable (fun e : I × J → Ω =>
    ⨅ q : Code I J K D, risk loss (fun i j => W (u i) (v j) (e (i,j))) q)
  exact Measurable.iInf (cellRisk_measurable loss W hW hm u v)

variable [Nonempty I] [Nonempty J] [Nonempty K] [Nonempty D]

include hb

omit [Fintype K] [MeasurableSpace Ω] [MeasurableSpace Y] in
theorem cellOptimum_mem (e : I × J → Ω) :
    optimum loss (fun i j => W (u i) (v j) (e (i,j))) K ∈ Set.Icc (0 : ℝ) 1 :=
  sampleOptimum_mem loss K W hb (Sum.elim u (Sum.elim v e))

include hW hm

theorem cellOptimum_integrable [Countable D] :
    Integrable (fun e : I × J → Ω => optimum loss (fun i j => W (u i) (v j) (e (i,j))) K)
      (Measure.pi (fun _ : I × J => μ)) := by
  refine (integrable_const (1 : ℝ)).mono'
    (cellOptimum_measurable loss K W hW hm u v).aestronglyMeasurable
    (Filter.Eventually.of_forall ?_)
  intro e
  obtain ⟨h₀,h₁⟩ := cellOptimum_mem loss K W hb u v e
  rwa [Real.norm_eq_abs, abs_of_nonneg h₀]

/-- Fitting a code after seeing the noise can only help in expectation. -/
theorem cellOptimum_integral_le [Countable D] :
    (∫ e : I × J → Ω, optimum loss (fun i j => W (u i) (v j) (e (i,j))) K
      ∂Measure.pi (fun _ : I × J => μ)) ≤
    optimum (fun L d => L d) (fun i j => cellMean μ loss W (u i) (v j)) K := by
  apply le_optimum
  intro q
  rw [← cellRisk_integral μ loss W hW hm hb u v q]
  exact integral_mono (cellOptimum_integrable μ loss K W hW hm hb u v)
    (cellRisk_integrable μ loss W hW hm hb u v q) fun _ =>
      optimum_le loss _ (fun y d => (hb y d).1) q

variable [Fintype D]

/-- One-sided uniform deviation over the label maps and readout tables. -/
theorem cellOptimum_lower {t : ℝ} (ht : 0 < t) :
    (Measure.pi (fun _ : I × J => μ)).real {e |
      t ≤ optimum (fun L d => L d) (fun i j => cellMean μ loss W (u i) (v j)) K -
        optimum loss (fun i j => W (u i) (v j) (e (i,j))) K} ≤
    (Fintype.card K : ℝ)^Fintype.card J *
      (Fintype.card D : ℝ)^(Fintype.card I * Fintype.card K) *
      Real.exp (-2 * (Fintype.card I : ℝ) * Fintype.card J * t^2) := by
  let S (q : Code I J K D) := {e : I × J → Ω |
    t ≤ risk (fun L d => L d) (fun i j => cellMean μ loss W (u i) (v j)) q -
      risk loss (fun i j => W (u i) (v j) (e (i,j))) q}
  refine (measureReal_mono (s₂ := ⋃ q, S q) ?_).trans ?_
  · intro e he
    obtain ⟨q,hq⟩ := optimum_attained loss (fun i j => W (u i) (v j) (e (i,j))) K
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    exact le_trans he (sub_le_sub (optimum_le_of_finite _ _ q) hq.ge)
  · refine (measureReal_iUnion_fintype_le S).trans ?_
    refine (Finset.sum_le_sum (fun q _ => cellRisk_lower μ loss W hW hm hb u v q ht)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_code, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_pow]

/-- Removing the cell noise increases expected optimal risk by at most
a chosen tolerance plus the probability penalty from the finite union. -/
theorem le_cellOptimum_integral_add {t : ℝ} (ht : 0 < t) :
    optimum (fun L d => L d) (fun i j => cellMean μ loss W (u i) (v j)) K ≤
    (∫ e : I × J → Ω, optimum loss (fun i j => W (u i) (v j) (e (i,j))) K
      ∂Measure.pi (fun _ : I × J => μ)) + t +
    (Fintype.card K : ℝ)^Fintype.card J *
      (Fintype.card D : ℝ)^(Fintype.card I * Fintype.card K) *
      Real.exp (-2 * (Fintype.card I : ℝ) * Fintype.card J * t^2) := by
  refine le_integral_add_of_lower_tail _ _ (cellOptimum_measurable loss K W hW hm u v)
    (cellOptimum_integrable μ loss K W hW hm hb u v)
    (fun e => (cellOptimum_mem loss K W hb u v e).1) ?_ ht.le
    (cellOptimum_lower μ loss K W hW hm hb u v ht)
  obtain ⟨q,hq⟩ := optimum_attained (fun L d => L d)
    (fun i j => cellMean μ loss W (u i) (v j)) K
  rw [hq]
  exact (avg_mono fun i j =>
    (cellMean_mem μ loss W hb (u i) (v j) (q.table i (q.label j))).2).trans_eq (avg_const 1)

end TongWorld.ObserverExtension
end
