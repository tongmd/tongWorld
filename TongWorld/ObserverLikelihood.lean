import TongWorld.ObserverPatchBounds
import TongWorld.ObserverTails

/-! # Limits of observer likelihoods away from a threshold

Subexponentially many training patches may overlap arbitrarily. Below
the threshold, success on one fixed patch already suffices. Above it,
the union bound vanishes because the expected optimum eventually stays
separated from the threshold.
-/

open MeasureTheory Filter
open scoped Topology
namespace TongWorld.ObserverExtension

variable {Ω Y D : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (loss : Y → D → ℝ)
    (K : Type*) (W : Ω → Ω → Ω → Y)

/-- The pass event contains the success event of any single patch. -/
theorem one_sub_testFailure_le_patchProb {U : Type*} [Fintype U] {a b L : ℕ}
    (e : Fin L → Patch a b ↪ U) (j : Fin L) (δ : ℝ)
    (hf : Measurable (sampleOptimum (I := Fin a) (J := Fin b) loss K W)) :
    1 - testFailure a b μ loss K W δ ≤ patchProb μ loss K W e δ := by
  let S := {x : Patch a b → Ω | δ < sampleOptimum loss K W x}
  have hs : MeasurableSet S := measurableSet_lt measurable_const hf
  let ν := Measure.pi (fun _ : Patch a b => μ)
  have hp := iid_projection μ (e j)
  calc
    _ = ν.real Sᶜ := by rw [measureReal_compl hs, measureReal_univ_eq_one]; rfl
    _ = (Measure.pi (fun _ : U => μ)).real
        ((fun x i => x (e j i)) ⁻¹' Sᶜ) := by
      exact (hp.measureReal_preimage hs.compl.nullMeasurableSet).symm
    _ ≤ _ := by
      refine measureReal_mono ?_
      intro x hx
      change ¬ δ < sampleOptimum loss K W (fun i => x (e j i)) at hx
      exact Set.mem_iUnion.mpr ⟨j, le_of_not_gt hx⟩

variable [Nonempty D] [Nonempty K]
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (hf : ∀ r c : ℕ, 0 < r → 0 < c →
      Measurable (sampleOptimum (I := Fin r) (J := Fin c) loss K W))

include hb hf

/-- For an optimum limit strictly below the threshold, the probability of a
test failure vanishes along every sequence of growing rectangles. -/
theorem testFailure_limit (r c : ℕ → ℕ)
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop)
    {δ : ℝ} (hlt : sampleLimit μ loss K W < δ) :
    Tendsto (fun n => testFailure (r n) (c n) μ loss K W δ) atTop (𝓝 0) := by
  have he := sub_pos.mpr hlt
  have hi := sampleIntegrable_of_measurable μ loss K W hb hf
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (single_tail_limit r c hr hc he)
  filter_upwards [hr.eventually_gt_atTop 0, hc.eventually_gt_atTop 0] with n hrn hcn
  exact testFailure_small μ loss K W hb hf hrn hcn he
    (by linarith [sampleMean_le_limit_of_integrable μ loss K W hb hi hrn hcn])

/-- At a parameter off the threshold, the likelihood of at least one pass
tends to the indicator of a strictly subthreshold limiting optimum. -/
theorem patchProb_limit {T : ℕ → Type*} [∀ n, Fintype (T n)]
    (r c M : ℕ → ℕ) (e : ∀ n, Fin (M n) → Patch (r n) (c n) ↪ T n)
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop)
    (hM : ∀ n, 0 < M n)
    (hg : Tendsto (fun n => Real.log (M n) / min (r n : ℝ) (c n : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hne : sampleLimit μ loss K W ≠ δ) :
    Tendsto (fun n => patchProb μ loss K W (e n) δ) atTop
      (𝓝 (if sampleLimit μ loss K W < δ then (1:ℝ) else 0)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [if_pos hlt]
    have ht := testFailure_limit μ loss K W hb hf r c hr hc hlt
    have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hl := h1.sub ht
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h1 ?_
      (Eventually.of_forall fun _ => measureReal_le_one)
    filter_upwards [hr.eventually_gt_atTop 0, hc.eventually_gt_atTop 0] with n hrn hcn
    exact one_sub_testFailure_le_patchProb μ loss K W (e n) ⟨0,hM n⟩ δ (hf _ _ hrn hcn)
  · rw [if_neg (not_lt.mpr hgt.le)]
    obtain ⟨u,hδ,hu⟩ := exists_between hgt
    have he := sub_pos.mpr hδ
    have hi := sampleIntegrable_of_measurable μ loss K W hb hf
    have ht := sampleMean_tendsto_of_integrable μ loss K W hb hi hr hc
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
      (many_tail_limit r c M hr hc hM hg he)
    filter_upwards [hr.eventually_gt_atTop 0, hc.eventually_gt_atTop 0,
      ht.eventually (lt_mem_nhds hu)] with n hrn hcn hn
    exact patchProb_small μ loss K W hb hf (e n) hrn hcn he (by linarith)

end TongWorld.ObserverExtension
