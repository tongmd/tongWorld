import TongWorld.ObserverPopulation
import TongWorld.ObserverRectangle
import TongWorld.ObserverStep

/-! # Testing a rectangular code against a general population kernel

Both the population and the empirical optimization pay at most the mean
of the same pointwise error envelope. The empirical optimizer may depend
on the entire sample.
-/

noncomputable section
open MeasureTheory Filter
namespace TongWorld.ObserverExtension

variable {Ω K D : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Fin m) (g : Ω → Fin n)
    (hf : Measurable f) (hg : Measurable g)

include hf hg in
theorem type_integral (F : Fin m → Fin n → ℝ) (hF : ∀ i j, |F i j| ≤ 1) :
    Integrable (fun p : Ω × Ω => F (f p.1) (g p.2)) (μ.prod μ) ∧
    (∫ p, F (f p.1) (g p.2) ∂μ.prod μ) =
      ∑ i, ∑ j, μ.real {x | f x = i} * μ.real {y | g y = j} * F i j := by
  have hp : MeasurePreserving f μ (μ.map f) := ⟨hf,rfl⟩
  have hq : MeasurePreserving g μ (μ.map g) := ⟨hg,rfl⟩
  let G (p : Fin m × Fin n) := F p.1 p.2
  have hi : Integrable G ((μ.map f).prod (μ.map g)) := by
    refine (integrable_const (1:ℝ)).mono' (measurable_of_finite G).aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => by simpa [G] using hF p.1 p.2
  refine ⟨((hp.prod hq).integrable_comp hi.aestronglyMeasurable).mpr hi,
    (integrated_sample (hp.prod hq) hi).trans ?_⟩
  rw [integral_fintype G hi,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : ({(i,j)} : Set (Fin m × Fin n)) = ({i} : Set (Fin m)) ×ˢ ({j} : Set (Fin n)) := by
    ext p
    simp [Prod.ext_iff]
  rw [measureReal_def,he,Measure.prod_prod,Measure.map_apply hf (measurableSet_singleton _),
    Measure.map_apply hg (measurableSet_singleton _),ENNReal.toReal_mul,smul_eq_mul]
  rfl

variable (L : Ω → Ω → D → ℝ) (P : Fin m → Fin n → D → ℝ) [Fintype D]
    (hL : ∀ u v d, 0 ≤ L u v d ∧ L u v d ≤ 1)
    (hm : ∀ d, Measurable fun p : Ω × Ω => L p.1 p.2 d)
    (hP : ∀ i j d, 0 ≤ P i j d ∧ P i j d ≤ 1)

def rectangleError (p : Ω × Ω) : ℝ := ∑ d, |L p.1 p.2 d - P (f p.1) (g p.2) d|

omit [MeasurableSpace Ω] in
private theorem envelope_single (p : Ω × Ω) (d : D) :
    |L p.1 p.2 d - P (f p.1) (g p.2) d| ≤ rectangleError f g L P p :=
  Finset.single_le_sum (f := fun k => |L p.1 p.2 k - P (f p.1) (g p.2) k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ d)

include hf hg hL hm hP in
theorem population_step_test [MeasurableSpace K] [MeasurableSpace D]
    (s : Fin n → K) (b : Fin m → K → D) :
    population μ L K ≤
      (∑ i, ∑ j, μ.real {x | f x = i} * μ.real {y | g y = j} * P i j (b i (s j))) +
      ∫ p, rectangleError f g L P p ∂μ.prod μ := by
  obtain ⟨hi,he⟩ := type_integral μ f g hf hg (fun i j => P i j (b i (s j)))
    (fun i j => by rw [abs_of_nonneg (hP _ _ _).1]; exact (hP _ _ _).2)
  have herr := rectangle_error_integrable μ L hm hL f g P hf hg hP
  refine (population_test μ L (fun u v d => (hL u v d).1) (fun v => s (g v))
    (fun u k => b (f u) k) ((measurable_of_finite s).comp hg)
    (fun k => (measurable_of_finite fun i => b i k).comp hf)).trans ?_
  unfold rectangleError
  rw [← he, ← integral_add hi herr]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => (hL _ _ _).1) (hi.add herr)
    (Eventually.of_forall ?_)
  intro p
  have he' := (abs_le.mp (envelope_single f g L P p (b (f p.1) (s (g p.2))))).2
  exact (sub_le_iff_le_add'.mp he')

omit [MeasurableSpace Ω] in
include hP in
theorem sample_step_test {I J : Type*} [Fintype I] [Fintype J] [Nonempty D]
    (K : Type*) [Nonempty K] (u : I → Ω) (v : J → Ω) :
    optimum (fun l d => l d) (fun i j => P (f (u i)) (g (v j))) K ≤
      optimum (fun l d => l d) (fun i j => L (u i) (v j)) K +
        avg (fun i j => rectangleError f g L P (u i,v j)) := by
  refine compare (fun (l : D → ℝ) d => l d) (fun i j => L (u i) (v j)) K
    (fun p : Fin m × Fin n => fun d => P p.1 p.2 d)
    (fun i j => (f (u i),g (v j))) id _ (fun p d => (hP p.1 p.2 d).1) ?_
  intro i j d
  have ha := (abs_le.mp (envelope_single f g L P (u i,v j) d)).1
  change P (f (u i)) (g (v j)) d ≤ L (u i) (v j) d + rectangleError f g L P (u i,v j)
  change -rectangleError f g L P (u i,v j) ≤ L (u i) (v j) d - P (f (u i)) (g (v j)) d at ha
  linarith

end TongWorld.ObserverExtension
end
