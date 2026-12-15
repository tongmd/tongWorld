import TongWorld.ObserverCellERM
import TongWorld.ObserverFubini
import TongWorld.ObserverPatchBounds
import TongWorld.ObserverReadoutGrid

/-!
# Area bounds for a noise floor

Conditional on the row and column inputs, cell losses are independent
for each fixed grid code. A union bound over the grid and over candidate
patches does not require the training patches to be independent.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace TongWorld.ObserverExtension

private theorem product_event_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) (ρ : Measure B) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {S : Set (A × B)} (hs : MeasurableSet S) {t : ℝ}
    (h : ∀ᵐ x ∂ν, ρ.real (Prod.mk x ⁻¹' S) ≤ t) :
    (ν.prod ρ).real S ≤ t := by
  have hi := Measure.integrable_measure_prodMk_left hs (measure_ne_top (ν.prod ρ) S)
  refine le_trans ?_ ((integral_mono_ae hi (integrable_const t) h).trans_eq (by simp))
  simp only [measureReal_def, Measure.prod_apply hs,
    integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (Measure.ae_measure_lt_top hs (measure_ne_top (ν.prod ρ) S)), le_refl]

variable {Ω Y D T : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (loss : Y → D → ℝ) [Nonempty D] (K : Type*) [Fintype K] [Nonempty K]
    (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    {η δ ξ : ℝ}
    (hfloor : ∀ᵐ p ∂μ.prod μ, ∀ d, η ≤ cellMean μ loss W p.1 p.2 d)

include hW hm hb hfloor

/-- The lower bound is needed only almost everywhere in the two latent
inputs. Every pair in a finite sample inherits it simultaneously. -/
theorem sample_noise_floor [Fintype D] {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (hgap : 0 < η - δ) :
    (samples μ (SampleIndex I J)).real {x | sampleOptimum loss K W x ≤ δ} ≤
      (Fintype.card K : ℝ)^Fintype.card J *
        (Fintype.card D : ℝ)^(Fintype.card I * Fintype.card K) *
        Real.exp (-2 * (Fintype.card I : ℝ) * Fintype.card J * (η - δ)^2) := by
  let A : Set (SampleIndex I J → Ω) := {x | sampleOptimum loss K W x ≤ δ}
  have ha : MeasurableSet A :=
    measurableSet_le (sampleOptimum_measurable loss K W hW hm) measurable_const
  have hp := joinSample_law (I := I) (J := J) μ
  have hfloor' : ∀ᵐ x ∂(samples μ I).prod (samples μ J),
      ∀ i j d, η ≤ cellMean μ loss W (x.1 i) (x.2 j) d :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      ((iid_coordinate μ i).prod (iid_coordinate μ j)).quasiMeasurePreserving.ae hfloor
  refine (hp.measureReal_preimage ha.nullMeasurableSet).symm.le.trans
    (product_event_le _ _ (hp.measurable ha) ?_)
  filter_upwards [hfloor'] with x hx
  have hlo : η ≤ optimum (fun L d => L d) (fun i j => cellMean μ loss W (x.1 i) (x.2 j)) K := by
    refine le_optimum _ _ fun u => ?_
    exact (avg_const (I := I) (J := J) η).ge.trans (avg_mono fun i j =>
      hx i j (u.table i (u.label j)))
  refine le_trans (measureReal_mono ?_) (cellOptimum_lower μ loss K W hW hm hb x.1 x.2 hgap)
  intro z hz
  exact sub_le_sub hlo hz

variable {M r c N : ℕ} [Fintype T]

/-- Rounding costs ξ in the threshold. Overlapping patches cost only
a factor M and each code uses c labels and r times |K| readouts. -/
theorem patchProb_noise_floor (point : Fin N → D) (round : D → Fin N)
    (hround : ∀ y d, loss y (point (round d)) ≤ loss y d + ξ)
    (e : Fin M → Patch r c ↪ T) (hr : 0 < r) (hc : 0 < c) (hgap : 0 < η - δ - ξ) :
    patchProb μ loss K W e δ ≤
      (M : ℝ) * (Fintype.card K : ℝ)^c * (N : ℝ)^(r * Fintype.card K) *
        Real.exp (-2 * (r:ℝ) * c * (η - δ - ξ)^2) := by
  letI : NeZero r := ⟨hr.ne'⟩
  letI : NeZero c := ⟨hc.ne'⟩
  letI : Nonempty (Fin N) := Nonempty.map round ‹Nonempty D›
  let L (y : Y) (i : Fin N) := loss y (point i)
  have hmL (i : Fin N) : Measurable (fun y => L y i) := hm _
  have hbL (y : Y) (i : Fin N) : 0 ≤ L y i ∧ L y i ≤ 1 := hb _ _
  have hfL : ∀ᵐ p ∂μ.prod μ, ∀ i, η ≤ cellMean μ L W p.1 p.2 i :=
    hfloor.mono fun p hp i => hp (point i)
  let S : Set (Patch r c → Ω) := {x | sampleOptimum L K W x ≤ δ + ξ}
  have hs : MeasurableSet S :=
    measurableSet_le (sampleOptimum_measurable L K W hW hmL) measurable_const
  have hcell := sample_noise_floor (I := Fin r) (J := Fin c) μ L K W hW hmL hbL hfL
    (show 0 < η - (δ + ξ) by rwa [← sub_sub])
  rw [Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,← sub_sub] at hcell
  let C := (Fintype.card K : ℝ)^c * (N : ℝ)^(r * Fintype.card K) *
    Real.exp (-2 * (r:ℝ) * c * (η - δ - ξ)^2)
  unfold patchProb
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine le_trans (b := ∑ _ : Fin M, C) (Finset.sum_le_sum ?_) ?_
  · intro j _
    have hproj := (iid_projection μ (e j)).measureReal_preimage hs.nullMeasurableSet
    refine (measureReal_mono ?_).trans (hproj.le.trans hcell)
    intro x hx
    let X := sampleArray W (fun i => x (e j i))
    exact (grid_cost loss X K point round (fun y d => (hb y d).1) hround).2.trans
      (add_le_add_right hx ξ)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C,
      mul_assoc, le_refl]

section GrowingArrays

variable {r c M : ℕ → ℕ} {U : ℕ → Type*} [∀ n, Fintype (U n)]
    (point : Fin N → D) (round : D → Fin N)
    (hround : ∀ y d, loss y (point (round d)) ≤ loss y d + ξ)
    (e : ∀ n, Fin (M n) → Patch (r n) (c n) ↪ U n)
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop)
    {ρ γ : ℝ} (hg : Tendsto (fun n => Real.log (M n) / ((r n : ℝ) * c n)) atTop (𝓝 ρ))
    (hgap : 0 < η - δ - ξ)

include hround hr hc hg hgap

/-- For any rate strictly below the cell tail exponent minus the growth
rate of the patch count, the area bound holds for all sufficiently large
arrays. In particular ρ may be zero or strictly positive. -/
theorem patchProb_noise_floor_eventually
    (hrate : ρ + γ < 2 * (η - δ - ξ)^2) :
    ∀ᶠ n in atTop, patchProb μ loss K W (e n) δ ≤
      Real.exp (-γ * ((r n : ℝ) * c n)) := by
  let τ := (2 * (η - δ - ξ)^2 - (ρ + γ)) / 3
  have ht : 0 < τ := div_pos (sub_pos.mpr hrate) (by norm_num)
  have hu : Tendsto (fun n => (r n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  have hv : Tendsto (fun n => (c n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hc
  filter_upwards [hr.eventually (eventually_gt_atTop 0),
    hc.eventually (eventually_gt_atTop 0),
    (hu.atTop_mul_const ht).eventually_ge_atTop (Real.log (Fintype.card K)),
    (hv.atTop_mul_const ht).eventually_ge_atTop (Fintype.card K * Real.log N),
    hg.eventually (gt_mem_nhds (lt_add_of_pos_right ρ ht))] with n hrn hcn hK hN hM
  refine (patchProb_noise_floor μ loss K W hW hm hb hfloor point round hround
    (e n) hrn hcn hgap).trans ?_
  by_cases hz : M n = 0
  · rw [hz,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    exact (Real.exp_pos _).le
  have hm' : (0 : ℝ) < M n := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hk' : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hN' : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt (round (Classical.arbitrary D)).isLt)
  have hm'₁ : Real.log (M n) < (ρ + τ) * ((r n : ℝ) * c n) :=
    (div_lt_iff₀ (by positivity : 0 < (r n : ℝ) * c n)).mp hM
  have he (x : ℝ) (hx : 0 < x) (a : ℕ) : x^a = Real.exp (a * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  rw [he _ hk', he _ hN', ← Real.exp_log hm', ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_mul]
  change Real.log (Fintype.card K) ≤ (r n : ℝ) * τ at hK
  change (Fintype.card K : ℝ) * Real.log N ≤ (c n : ℝ) * τ at hN
  unfold τ at hK hN hm'₁
  linarith only [mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (c n)),
    mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (r n)),hm'₁]

/-- Vanishing probability of any successful patch for a fixed finite
precision and a subcritical exponential growth rate of the patch count. -/
theorem patchProb_noise_floor_tendsto (hrate : ρ < 2 * (η - δ - ξ)^2) :
    Tendsto (fun n => patchProb μ loss K W (e n) δ) atTop (𝓝 0) := by
  let γ := (2 * (η - δ - ξ)^2 - ρ) / 2
  have hγ : 0 < γ := half_pos (sub_pos.mpr hrate)
  have hu : Tendsto (fun n => (r n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  have hv : Tendsto (fun n => (c n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hc
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((hu.atTop_mul_atTop₀ hv).const_mul_atTop hγ)
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ ht
  have h := patchProb_noise_floor_eventually μ loss K W hW hm hb hfloor point round hround e
    hr hc hg hgap (show ρ + γ < 2 * (η - δ - ξ)^2 by unfold γ; linarith)
  simpa only [Function.comp_def,neg_mul] using h

end GrowingArrays

/-- For compact readouts with a common modulus the grid can be chosen
after fixing the asymptotic growth rate. No grid penalty then enters
the sufficient condition for vanishing success probability. -/
theorem patchProb_noise_floor_compact [MetricSpace D] [CompactSpace D]
    (hu : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧
      ∀ y d d', dist d d' < t → |loss y d - loss y d'| < ε)
    {r c M : ℕ → ℕ} {U : ℕ → Type*} [∀ n, Fintype (U n)]
    (e : ∀ n, Fin (M n) → Patch (r n) (c n) ↪ U n)
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop)
    {ρ : ℝ} (hg : Tendsto (fun n => Real.log (M n) / ((r n : ℝ) * c n)) atTop (𝓝 ρ))
    (hgap : 0 < η - δ) (hrate : ρ < 2 * (η - δ)^2) :
    Tendsto (fun n => patchProb μ loss K W (e n) δ) atTop (𝓝 0) := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun k : ℕ => 2 * (η - δ - 1 / (k + 1 : ℝ))^2)
      atTop (𝓝 (2 * (η - δ)^2)) := by
    simpa only [sub_zero] using ((ht.const_sub (η - δ)).pow 2).const_mul 2
  obtain ⟨k,hk,hk'⟩ := ((ht.eventually (gt_mem_nhds hgap)).and
    (hlim.eventually (lt_mem_nhds hrate))).exists
  obtain ⟨m,_,point,round,hround⟩ := loss_readout_grid loss hu
    (show 0 < 1 / (k + 1 : ℝ) by positivity)
  exact patchProb_noise_floor_tendsto μ loss K W hW hm hb hfloor point round hround e
    hr hc hg (sub_pos.mpr hk) hk'

end TongWorld.ObserverExtension
end
