import TongWorld.ObserverPatches

/-!
# Selection bounds with overlapping training patches

Each candidate restricts the underlying i.i.d. array by an injection.
Only the marginal law of each patch enters the union bound.
-/

noncomputable section
open MeasureTheory
namespace TongWorld.ObserverExtension

variable {Ω Y D T : Type*} [MeasurableSpace Ω] [Fintype T]
    {M r c : ℕ} {δ ε : ℝ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (loss : Y → D → ℝ) [Nonempty D]
    (K : Type*) [Nonempty K] (W : Ω → Ω → Ω → Y)
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (hf : ∀ r c : ℕ, 0 < r → 0 < c →
      Measurable (sampleOptimum (I := Fin r) (J := Fin c) loss K W))

include hb hf in
theorem patchProb_small (e : Fin M → Patch r c ↪ T) (hr : 0 < r) (hc : 0 < c)
    (he : 0 < ε) (h : δ ≤ sampleMean (Fin r) (Fin c) μ loss K W - ε) :
    patchProb μ loss K W e δ ≤ (M:ℝ) * tail r c ε := by
  letI : NeZero r := ⟨hr.ne'⟩
  letI : NeZero c := ⟨hc.ne'⟩
  let S : Set (Patch r c → Ω) := {x | sampleOptimum loss K W x ≤ δ}
  have hs : MeasurableSet S := measurableSet_le (hf r c hr hc) measurable_const
  have ht := (sampleOptimum_tails_of_measurable μ loss K W (hf r c hr hc) hb he).1
  rw [Fintype.card_fin,Fintype.card_fin] at ht
  unfold patchProb
  refine (measureReal_iUnion_fintype_le _).trans ?_
  rw [show (M:ℝ) * tail r c ε = ∑ _ : Fin M, tail r c ε by simp [nsmul_eq_mul]]
  refine Finset.sum_le_sum fun j _ => ?_
  have hproj := (iid_projection μ (e j)).measureReal_preimage hs.nullMeasurableSet
  refine hproj.le.trans ((measureReal_mono ?_).trans ht)
  exact fun x hx => le_trans (show sampleOptimum loss K W x ≤ δ from hx) h

include hb hf in
theorem testFailure_small (hr : 0 < r) (hc : 0 < c)
    (he : 0 < ε) (h : sampleMean (Fin r) (Fin c) μ loss K W + ε ≤ δ) :
    testFailure r c μ loss K W δ ≤ tail r c ε := by
  letI : NeZero r := ⟨hr.ne'⟩
  letI : NeZero c := ⟨hc.ne'⟩
  have ht := (sampleOptimum_tails_of_measurable μ loss K W (hf r c hr hc) hb he).2
  rw [Fintype.card_fin,Fintype.card_fin] at ht
  exact (measureReal_mono fun _ hx => h.trans (le_of_lt hx)).trans ht

end TongWorld.ObserverExtension
end
