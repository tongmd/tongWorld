import TongWorld.ObserverFubini

/-! # Population risk for an observer

The column label is a measurable function of the column input. A row
uses one measurable prediction for each label. The two variables are
sampled independently, and the loss is already averaged over cell noise.
-/

noncomputable section
open MeasureTheory Filter
namespace TongWorld.ObserverExtension

variable {Ω Y D K : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace K]
    (μ : Measure Ω) (L : Ω → Ω → D → ℝ)

/-- Infimum over genuinely measurable population codes. -/
def population (K : Type*) [MeasurableSpace K] : ℝ :=
  sInf {x : ℝ | ∃ (s : Ω → K) (g : Ω → K → D), Measurable s ∧
    (∀ k, Measurable fun u => g u k) ∧
    x = ∫ p, L p.1 p.2 (g p.1 (s p.2)) ∂μ.prod μ}

theorem population_test (h0 : ∀ u v d, 0 ≤ L u v d)
    (s : Ω → K) (g : Ω → K → D) (hs : Measurable s) (hg : ∀ k, Measurable fun u => g u k) :
    population μ L K ≤ ∫ p, L p.1 p.2 (g p.1 (s p.2)) ∂μ.prod μ := by
  apply csInf_le _ (show _ ∈ {x : ℝ | ∃ (s : Ω → K) (g : Ω → K → D), Measurable s ∧
    (∀ k, Measurable fun u => g u k) ∧
    x = ∫ p, L p.1 p.2 (g p.1 (s p.2)) ∂μ.prod μ} from ⟨s,g,hs,hg,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨s',g',_,_,rfl⟩
  exact integral_nonneg fun _ => h0 _ _ _

theorem le_population [Nonempty K] [Nonempty D] {t : ℝ}
    (h : ∀ (s : Ω → K) (g : Ω → K → D), Measurable s → (∀ k, Measurable fun u => g u k) →
       t ≤ ∫ p, L p.1 p.2 (g p.1 (s p.2)) ∂μ.prod μ) :
    t ≤ population μ L K := by
  obtain ⟨k⟩ := ‹Nonempty K›
  obtain ⟨d⟩ := ‹Nonempty D›
  refine le_csInf ⟨_,fun _ => k, fun _ _ => d, measurable_const, fun _ => measurable_const,rfl⟩ ?_
  rintro x ⟨s,g,hs,hg,rfl⟩
  exact h s g hs hg

variable [IsProbabilityMeasure μ] [MeasurableSpace Y] [Countable K]
    [MeasurableSingletonClass K] (loss : Y → D → ℝ) (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : Measurable (fun p : Y × D => loss p.1 p.2))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)

include hW hm hb in
theorem population_code_integrable (s : Ω → K) (g : Ω → K → D)
    (hs : Measurable s) (hg : ∀ k, Measurable fun u => g u k) :
    Integrable (fun p : (Ω × Ω) × Ω => loss (W p.1.1 p.1.2 p.2) (g p.1.1 (s p.1.2)))
      ((μ.prod μ).prod μ) := by
  have hg' : Measurable (fun p : Ω × K => g p.1 p.2) := measurable_from_prod_countable hg
  have h : Measurable (fun p : (Ω × Ω) × Ω =>
      loss (W p.1.1 p.1.2 p.2) (g p.1.1 (s p.1.2))) :=
    hm.comp ((hW.comp (by fun_prop :
      Measurable (fun p : (Ω × Ω) × Ω => (p.1.1,p.1.2,p.2)))).prodMk
      (hg'.comp (by fun_prop : Measurable (fun p : (Ω × Ω) × Ω => (p.1.1,s p.1.2)))))
  refine (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable (Eventually.of_forall ?_)
  intro p
  rw [Real.norm_eq_abs,abs_of_nonneg (hb _ _).1]
  exact (hb _ _).2

include hW hm hb in
theorem sampleMean_le_code {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (hi : Integrable (sampleOptimum loss K W) (samples μ (SampleIndex I J)))
    (s : Ω → K) (g : Ω → K → D) (hs : Measurable s) (hg : ∀ k, Measurable fun u => g u k) :
    sampleMean I J μ loss K W ≤
      ∫ p, cellMean μ loss W p.1 p.2 (g p.1 (s p.2)) ∂μ.prod μ := by
  let F (p : (Ω × Ω) × Ω) := loss (W p.1.1 p.1.2 p.2) (g p.1.1 (s p.1.2))
  have hF := population_code_integrable μ loss W hW hm hb s g hs hg
  let ν := ((samples μ I).prod (samples μ J)).prod (samples μ (I × J))
  let f (i : I) (j : J) (x : ((I → Ω) × (J → Ω)) × (I × J → Ω)) :=
    F ((x.1.1 i,x.1.2 j),x.2 (i,j))
  have hmarg (i : I) (j : J) := ((iid_coordinate μ i).prod
    (iid_coordinate μ j)).prod (iid_coordinate μ (i,j))
  have hi' (i : I) (j : J) : Integrable (f i j) ν :=
    ((hmarg i j).integrable_comp hF.aestronglyMeasurable).mpr hF
  have he (i : I) (j : J) : (∫ x, f i j x ∂ν) = ∫ p, F p ∂(μ.prod μ).prod μ :=
    integrated_sample (hmarg i j) hF
  obtain ⟨hint,heq⟩ := integral_avg ν f hi'
  simp_rw [he] at heq
  rw [avg_const, integral_prod F hF] at heq
  have hp := joinSample_law (I := I) (J := J) μ
  have hint' := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  refine (integrated_sample hp hi).ge.trans ((integral_mono hint' hint ?_).trans_eq heq)
  intro x
  exact optimum_le loss (sampleArray W (joinSample x)) (fun y d => (hb y d).1)
    ⟨fun j => s (x.1.2 j),fun i k => g (x.1.1 i) k⟩

include hW hm hb in
theorem sampleLimit_le_population [Nonempty K] [Nonempty D] (hi : SampleIntegrable μ loss K W) :
    sampleLimit μ loss K W ≤ population μ (cellMean μ loss W) K := by
  apply le_population
  intro s g hs hg
  exact ciSup_le fun p => sampleMean_le_code μ loss W hW hm hb
    (hi _ _ (Nat.succ_pos p.1) (Nat.succ_pos p.2)) s g hs hg

end TongWorld.ObserverExtension
end
