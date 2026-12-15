import TongWorld.ObserverExtension
import TongWorld.BoundedDifferences

/-! # Concentration for one sampled observer array

Independent coordinates supply row, column and cell inputs to a shared
observation kernel. Each input can change only its own row, column or cell.
The bound on the optimal risk does not involve the number of codes.
-/

noncomputable section
open scoped Classical
open MeasureTheory
namespace TongWorld.ObserverExtension

variable {I J Ω Y D : Type*}

/-- Independent inputs are indexed by rows, columns and cells, in that order. -/
abbrev SampleIndex (I J : Type*) := I ⊕ (J ⊕ I × J)

def sampleArray (W : Ω → Ω → Ω → Y) (x : SampleIndex I J → Ω) (i : I) (j : J) : Y :=
  W (x (.inl i)) (x (.inr (.inl j))) (x (.inr (.inr (i,j))))

variable [Fintype I] [Fintype J]

def sampleOptimum (loss : Y → D → ℝ) (K : Type*) (W : Ω → Ω → Ω → Y)
    (x : SampleIndex I J → Ω) : ℝ :=
  optimum loss (sampleArray W x) K

def sampleMean (I J : Type*) [Fintype I] [Fintype J] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (loss : Y → D → ℝ) (K : Type*)
    (W : Ω → Ω → Ω → Y) : ℝ :=
  ∫ x, sampleOptimum loss K W x ∂Measure.pi (fun _ : SampleIndex I J => μ)

section Measurability
variable [MeasurableSpace Ω] [MeasurableSpace Y]

omit [Fintype I] [Fintype J] in
theorem sampleArray_measurable (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2)) :
    Measurable (sampleArray (I := I) (J := J) W) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  have he (a : SampleIndex I J) : Measurable (fun x : SampleIndex I J → Ω => x a) :=
    measurable_pi_apply a
  exact hW.comp ((he (.inl i)).prodMk
    ((he (.inr (.inl j))).prodMk (he (.inr (.inr (i,j))))))

/-- A finite state alphabet and countably many readouts give a countable
infimum of measurable risks, without selecting an optimizer. -/
theorem sampleOptimum_measurable [Countable D] (loss : Y → D → ℝ) (K : Type*) [Fintype K]
    (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d)) :
    Measurable (sampleOptimum (I := I) (J := J) loss K W) := by
  letI : Countable (Code I J K D) := Function.Injective.countable
    (f := fun u : Code I J K D => (u.label, u.table)) (by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl)
  change Measurable (fun x : SampleIndex I J → Ω =>
    ⨅ u : Code I J K D, risk loss (sampleArray W x) u)
  refine Measurable.iInf fun u => ?_
  unfold risk avg
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ?_) _
  have ha := sampleArray_measurable (I := I) (J := J) W hW
  exact (hm _).comp ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp ha))

end Measurability

variable [Nonempty I] [Nonempty J] [Nonempty D]

theorem sampleOptimum_mem (loss : Y → D → ℝ) (K : Type*) [Nonempty K] (W : Ω → Ω → Ω → Y)
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) (x : SampleIndex I J → Ω) :
    sampleOptimum loss K W x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · refine le_optimum loss (sampleArray W x) fun u => ?_
    exact (avg_const (I := I) (J := J) 0).ge.trans (avg_mono fun i j =>
      (hb (sampleArray W x i j) (u.table i (u.label j))).1)
  · obtain ⟨k⟩ := ‹Nonempty K›
    obtain ⟨d⟩ := ‹Nonempty D›
    refine (optimum_le loss (sampleArray W x) (fun y d => (hb y d).1)
      ⟨fun _ => k, fun _ _ => d⟩).trans ?_
    exact (avg_mono (fun i j => (hb (sampleArray W x i j) d).2)).trans_eq (avg_const 1)

theorem sampleOptimum_abs_le (loss : Y → D → ℝ) (K : Type*) [Nonempty K]
    (W : Ω → Ω → Ω → Y) (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (x : SampleIndex I J → Ω) : |sampleOptimum loss K W x| ≤ 1 := by
  obtain ⟨h0,h1⟩ := sampleOptimum_mem loss K W hb x
  rwa [abs_of_nonneg h0]

variable [MeasurableSpace Ω]

theorem sampleOptimum_integrable_of_measurable
    (μ : Measure Ω) [IsProbabilityMeasure μ] (loss : Y → D → ℝ) (K : Type*) [Nonempty K]
    (W : Ω → Ω → Ω → Y) (hf : Measurable (sampleOptimum (I := I) (J := J) loss K W))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) :
    Integrable (sampleOptimum loss K W) (Measure.pi (fun _ : SampleIndex I J => μ)) := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs]
  exact sampleOptimum_abs_le loss K W hb x

theorem sampleOptimum_integrable [MeasurableSpace Y] [Countable D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (loss : Y → D → ℝ)
    (K : Type*) [Fintype K] [Nonempty K] (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) :
    Integrable (sampleOptimum loss K W) (Measure.pi (fun _ : SampleIndex I J => μ)) :=
  sampleOptimum_integrable_of_measurable μ loss K W (sampleOptimum_measurable loss K W hW hm) hb

/-- The fraction of entries affected by one input coordinate. -/
def sampleSensitivity (I J : Type*) [Fintype I] [Fintype J] : SampleIndex I J → ℝ
  | .inl _ => 1 / (Fintype.card I : ℝ)
  | .inr (.inl _) => 1 / (Fintype.card J : ℝ)
  | .inr (.inr _) => 1 / ((Fintype.card I : ℝ) * Fintype.card J)

omit [MeasurableSpace Ω] in
theorem sampleOptimum_change (loss : Y → D → ℝ) (K : Type*) [Nonempty K]
    (W : Ω → Ω → Ω → Y) (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (a : SampleIndex I J) (x y : SampleIndex I J → Ω) (h : ∀ b, b ≠ a → x b = y b) :
    |sampleOptimum loss K W x - sampleOptimum loss K W y| ≤ sampleSensitivity I J a := by
  rcases a with i₀ | j₀ | ⟨i₀,j₀⟩
  · refine row_change loss (sampleArray W x) K (sampleArray W y) hb i₀ ?_
    intro i j hi
    unfold sampleArray
    rw [h (.inl i) (by simp [hi]), h (.inr (.inl j)) (by simp), h (.inr (.inr (i,j))) (by simp)]
  · refine column_change loss (sampleArray W x) K (sampleArray W y) hb j₀ ?_
    intro i j hj
    unfold sampleArray
    rw [h (.inl i) (by simp), h (.inr (.inl j)) (by simp [hj]), h (.inr (.inr (i,j))) (by simp)]
  · refine cell_change loss (sampleArray W x) K (sampleArray W y) hb i₀ j₀ ?_
    intro i j hij
    unfold sampleArray
    rw [h (.inl i) (by simp), h (.inr (.inl j)) (by simp),
      h (.inr (.inr (i,j))) (by simpa using hij)]

theorem sampleSensitivity_sq_sum (I J : Type*) [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] :
    (∑ a, sampleSensitivity I J a ^ 2) = varianceProxy (Fintype.card I) (Fintype.card J) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simpa only [sampleSensitivity, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, add_assoc] using
    proxy_identity (Fintype.card_pos (α := I)) (Fintype.card_pos (α := J))

/-- One-sided bounds for a single array. The input laws may differ across
rows, columns and cells. Only independence across the inputs is needed. -/
theorem sampleOptimum_product_tails
    (ν : SampleIndex I J → Measure Ω) [∀ a, IsProbabilityMeasure (ν a)]
    (loss : Y → D → ℝ) (K : Type*) [Nonempty K] (W : Ω → Ω → Ω → Y)
    (hf : Measurable (sampleOptimum (I := I) (J := J) loss K W))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi ν).real {x | sampleOptimum loss K W x ≤
        (∫ z, sampleOptimum loss K W z ∂Measure.pi ν) - ε} ≤
      tail (Fintype.card I) (Fintype.card J) ε ∧
    (Measure.pi ν).real {x | (∫ z, sampleOptimum loss K W z ∂Measure.pi ν) + ε ≤
        sampleOptimum loss K W x} ≤ tail (Fintype.card I) (Fintype.card J) ε := by
  have hb' : ∃ B : ℝ, ∀ x : SampleIndex I J → Ω, |sampleOptimum loss K W x| ≤ B :=
    ⟨1, sampleOptimum_abs_le loss K W hb⟩
  have hlow := bounded_differences_lower ν _ (sampleSensitivity I J) hf hb'
    (sampleOptimum_change loss K W hb) hε
  have hupp := bounded_differences_upper ν _ (sampleSensitivity I J) hf hb'
    (sampleOptimum_change loss K W hb) hε
  rw [sampleSensitivity_sq_sum] at hlow hupp
  constructor
  · refine (measureReal_mono ?_).trans hlow
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact le_sub_comm.mp hx
  · refine (measureReal_mono ?_).trans hupp
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact le_sub_iff_add_le'.mpr hx

theorem sampleOptimum_tails_of_measurable
    (μ : Measure Ω) [IsProbabilityMeasure μ] (loss : Y → D → ℝ)
    (K : Type*) [Nonempty K] (W : Ω → Ω → Ω → Y)
    (hf : Measurable (sampleOptimum (I := I) (J := J) loss K W))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun _ : SampleIndex I J => μ)).real
        {x | sampleOptimum loss K W x ≤ sampleMean I J μ loss K W - ε} ≤
      tail (Fintype.card I) (Fintype.card J) ε ∧
    (Measure.pi (fun _ : SampleIndex I J => μ)).real
        {x | sampleMean I J μ loss K W + ε ≤ sampleOptimum loss K W x} ≤
      tail (Fintype.card I) (Fintype.card J) ε :=
  sampleOptimum_product_tails (fun _ => μ) loss K W hf hb hε

theorem sampleOptimum_two_sided_of_measurable
    (μ : Measure Ω) [IsProbabilityMeasure μ] (loss : Y → D → ℝ)
    (K : Type*) [Nonempty K] (W : Ω → Ω → Ω → Y)
    (hf : Measurable (sampleOptimum (I := I) (J := J) loss K W))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun _ : SampleIndex I J => μ)).real
        {x | ε ≤ |sampleOptimum loss K W x - sampleMean I J μ loss K W|} ≤
      2 * tail (Fintype.card I) (Fintype.card J) ε := by
  obtain ⟨hl,hu⟩ := sampleOptimum_tails_of_measurable μ loss K W hf hb hε
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hl hu))
  intro x hx
  simp only [Set.mem_union, Set.mem_setOf_eq, le_abs] at hx ⊢
  rcases hx with h | h
  · exact Or.inr (le_sub_iff_add_le'.mp h)
  · exact Or.inl (by linarith)

section Countable
variable [MeasurableSpace Y] [Countable D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (loss : Y → D → ℝ)
    (K : Type*) [Fintype K] [Nonempty K] (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) {ε : ℝ} (hε : 0 < ε)

include hW hm hb hε

theorem sampleOptimum_lower :
    (Measure.pi (fun _ : SampleIndex I J => μ)).real
        {x | sampleOptimum loss K W x ≤ sampleMean I J μ loss K W - ε} ≤
      tail (Fintype.card I) (Fintype.card J) ε :=
  (sampleOptimum_tails_of_measurable μ loss K W (sampleOptimum_measurable loss K W hW hm) hb hε).1

theorem sampleOptimum_upper :
    (Measure.pi (fun _ : SampleIndex I J => μ)).real
        {x | sampleMean I J μ loss K W + ε ≤ sampleOptimum loss K W x} ≤
      tail (Fintype.card I) (Fintype.card J) ε :=
  (sampleOptimum_tails_of_measurable μ loss K W (sampleOptimum_measurable loss K W hW hm) hb hε).2

theorem sampleOptimum_two_sided :
    (Measure.pi (fun _ : SampleIndex I J => μ)).real
        {x | ε ≤ |sampleOptimum loss K W x - sampleMean I J μ loss K W|} ≤
      2 * tail (Fintype.card I) (Fintype.card J) ε :=
  sampleOptimum_two_sided_of_measurable μ loss K W (sampleOptimum_measurable loss K W hW hm) hb hε

end Countable

end TongWorld.ObserverExtension
end
