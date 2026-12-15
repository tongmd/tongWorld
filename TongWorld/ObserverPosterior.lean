import TongWorld.ObserverLikelihood
import TongWorld.ObserverSampleJoint

/-!
# Posterior selection from the sampling law

The candidate patches are arbitrary injections into the training inputs.
The test patch is drawn on fresh coordinates with the same directing
parameter. Neither one-patch tails nor likelihood convergence are assumed.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace TongWorld.ObserverExtension

variable {Ω Y D Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (π : Measure Z) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (loss : Y → D → ℝ) [Nonempty D] (K : Type*) [Nonempty K]
    (W : Z → Ω → Ω → Ω → Y) (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (hj : ∀ r c : ℕ, 0 < r → 0 < c → Measurable (fun p : Z × (Patch r c → Ω) =>
      sampleOptimum loss K (W p.1) p.2))

omit [Nonempty D] [Nonempty K] in
include hj in
private theorem section_measurable (z : Z) (r c : ℕ) (hr : 0 < r) (hc : 0 < c) :
    Measurable (sampleOptimum (I := Fin r) (J := Fin c) loss K (W z)) :=
  by
    have h : Measurable (fun x : Patch r c → Ω => (z,x)) := measurable_const.prodMk measurable_id
    have h' := (hj r c hr hc).comp h
    simp only [Function.comp_def] at h'
    exact h'

include hb hj in
theorem sample_heldout_bound {T : Type*} [Fintype T] {M r c a b : ℕ}
    (e : Fin M → Patch r c ↪ T) (ha : 0 < a) (hb' : 0 < b) (har : a ≤ r) (hbc : b ≤ c)
    (δ : ℝ) {ε : ℝ} (he : 0 < ε)
    (hz : 0 < ∫ z, patchProb μ loss K (W z) e δ ∂π) :
    (∫ z, patchProb μ loss K (W z) e δ * testFailure a b μ loss K (W z) (δ+2*ε) ∂π) /
      (∫ z, patchProb μ loss K (W z) e δ ∂π) ≤
      tail a b ε + M * tail r c ε / (∫ z, patchProb μ loss K (W z) e δ ∂π) := by
  have hr := ha.trans_le har
  have hc := hb'.trans_le hbc
  refine ObserverConstraints.integral_bayes_heldout_bound π
    (fun z => patchProb μ loss K (W z) e δ)
    (fun z => testFailure a b μ loss K (W z) (δ+2*ε))
    {z | sampleMean (Fin r) (Fin c) μ loss K (W z) ≤ δ+ε}
    _ _ (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    (patchProb_integrable π μ loss K W hj e δ hr hc)
    (patch_joint_integrable π μ loss K W hj e δ _ hr hc ha hb')
    (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun _ => measureReal_le_one) ?_ ?_ hz
  · intro z h
    have hf := section_measurable loss K W hj z
    have hi := sampleIntegrable_of_measurable μ loss K (W z) hb hf
    have ht := sampleMean_mono_of_integrable μ loss K (W z) hb hi ha hb' har hbc
    change sampleMean (Fin r) (Fin c) μ loss K (W z) ≤ δ+ε at h
    exact testFailure_small μ loss K (W z) hb hf ha hb' he (by linarith)
  · intro z h
    change ¬ sampleMean (Fin r) (Fin c) μ loss K (W z) ≤ δ+ε at h
    exact patchProb_small μ loss K (W z) hb (section_measurable loss K W hj z)
      e hr hc he (by linarith)

include hb hj in
/-- Posterior densities converge in L¹ and, on independently resampled
tests of growing dimensions, posterior failure tends to zero. -/
theorem sample_posterior_limit {T : ℕ → Type*} [∀ n, Fintype (T n)]
    (r c a b M : ℕ → ℕ) (e : ∀ n, Fin (M n) → Patch (r n) (c n) ↪ T n)
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop)
    (ha : Tendsto a atTop atTop) (hb' : Tendsto b atTop atTop)
    (hpos : ∀ n, 0 < r n ∧ 0 < c n ∧ 0 < a n ∧ 0 < b n ∧ 0 < M n)
    (hg : Tendsto (fun n => Real.log (M n) / min (r n:ℝ) (c n:ℝ)) atTop (𝓝 0))
    (δ : ℝ) (hboundary : ∀ᵐ z ∂π, sampleLimit μ loss K (W z) ≠ δ)
    (hgood : 0 < π.real {z | sampleLimit μ loss K (W z) < δ}) :
    let p := fun n z => patchProb μ loss K (W z) (e n) δ
    let q := fun z => if sampleLimit μ loss K (W z) < δ then (1:ℝ) else 0
    (∀ᶠ n in atTop, 0 < ∫ z, p n z ∂π) ∧
    Tendsto (fun n => ∫ z, |p n z / (∫ y, p n y ∂π) - q z / (∫ y, q y ∂π)| ∂π)
      atTop (𝓝 0) ∧
    Tendsto (fun n =>
      (∫ z, p n z * testFailure (a n) (b n) μ loss K (W z) δ ∂π) /
        (∫ z, p n z ∂π)) atTop (𝓝 0) := by
  let p := fun n z => patchProb μ loss K (W z) (e n) δ
  let q := fun z => if sampleLimit μ loss K (W z) < δ then (1:ℝ) else 0
  let fail := fun n z => testFailure (a n) (b n) μ loss K (W z) δ
  let S := {z | sampleLimit μ loss K (W z) < δ}
  have hs : MeasurableSet S := measurableSet_lt (sampleLimit_measurable μ loss K W hj) measurable_const
  have heq : q = S.indicator (fun _ => (1:ℝ)) := by ext z; simp [q,S,Set.indicator]
  have hq : Integrable q π := heq.symm ▸ (integrable_const _).indicator hs
  have hz : 0 < ∫ z, q z ∂π := by
    rw [heq,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
    exact hgood
  have hp (n) : Integrable (p n) π :=
    patchProb_integrable π μ loss K W hj _ δ (hpos n).1 (hpos n).2.1
  have hb1 (n z) : |p n z| ≤ 1 := by
    unfold p patchProb
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hbq (z) : |q z| ≤ 1 := by unfold q; split <;> simp
  have hl : ∀ᵐ z ∂π, Tendsto (fun n => p n z) atTop (𝓝 (q z)) := by
    filter_upwards [hboundary] with z h
    exact patchProb_limit μ loss K (W z) hb (section_measurable loss K W hj z)
      r c M e hr hc (fun n => (hpos n).2.2.2.2) hg h
  obtain ⟨hp0,ht⟩ := posterior_L1 π p q hp hq hb1 hbq hl hz
  refine ⟨hp0,ht,failure_limit π p q fail hp hb1 ?_ ?_ hl ?_ hz⟩
  · intro n
    exact patch_joint_integrable π μ loss K W hj (e n) δ δ (hpos n).1
      (hpos n).2.1 (hpos n).2.2.1 (hpos n).2.2.2.1
  · intro n z
    unfold fail testFailure
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · exact Eventually.of_forall fun z h =>
      testFailure_limit μ loss K (W z) hb (section_measurable loss K W hj z)
        a b ha hb' (by by_contra hh; exact h (if_neg hh))

end TongWorld.ObserverExtension
end
