import TongWorld.SparseGibbs
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Deleting edges and changing a common positive harmonic -/

noncomputable section
namespace TongWorld
open MeasureTheory Filter
open scoped Classical

variable {n j : ℕ} {b : ℝ} {E H : Finset (CircleGraphEdge n)}

private def arcIntegral (E : Finset (CircleGraphEdge n)) (j : ℕ)
    (w : CircleGraphEdge n → ℝ) : ℝ :=
  ∫ θ, ∏ e ∈ E, shiftedEdge j (w e) θ e ∂circleProduct n

private theorem arc_flow (E : Finset (CircleGraphEdge n)) (j : ℕ)
    (w : CircleGraphEdge n → ℝ) :
    arcIntegral E j w =
      ∑ s : E → Fin 3, if ∀ v, flowDiv (fun e : E => e.val.val) (fun _ => j) s v = 0 then
        ∏ e : E, FourierFlow.modeWeight (w e.val) (charge (s e)) else 0 := by
  rw [← fourier_flow_conservation_theorem (fun e : E => e.val.val) (fun _ => j)
    (fun e => w e.val), Fintype.card_coe, heteroPartition, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only
  rw [Finset.prod_coe_sort E (fun e => localKernel j (w e) (θ e.val.1) (θ e.val.2)),
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by unfold shiftedEdge localKernel; ring

/-- Scaling every harmonic by the same positive integer preserves the flow constraints. -/
theorem shiftedPartition_harmonic (E : Finset (CircleGraphEdge n)) (hj : 0 < j) (b : ℝ) :
    shiftedPartition E j b = shiftedPartition E 1 b := by
  change arcIntegral E j (fun _ => b) = arcIntegral E 1 (fun _ => b)
  rw [arc_flow,arc_flow]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine if_congr (forall_congr' fun v => ?_) rfl rfl
  have h : flowDiv (fun e : E => e.val.val) (fun _ => j) s v =
      flowDiv (fun e : E => e.val.val) (fun _ => 1) s v * (j:ℤ) := by
    simp only [flowDiv, sub_mul,Finset.sum_mul,ite_mul,zero_mul,Nat.cast_one,mul_one]
  rw [h,mul_eq_zero]
  simp [hj.ne']

/-- A subgraph may omit any edges, including all the edges at a vertex. -/
theorem shiftedPartition_subgraph (h : H ⊆ E) (j : ℕ) (hb : 0 ≤ b) :
    shiftedPartition H j b ≤ shiftedPartition E j b := by
  let w (e : CircleGraphEdge n) := if e ∈ H then b else 0
  have he : shiftedPartition H j b = arcIntegral E j w := by
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    exact (Finset.prod_congr rfl (s₁:=H) (f:=shiftedEdge j b θ)
      (g:=fun e => shiftedEdge j (w e) θ e) (fun e he => by simp [w,he])).trans
      (Finset.prod_subset h (fun e _ he => by simp [w,he,shiftedEdge]))
  rw [he]
  change arcIntegral E j w ≤ arcIntegral E j (fun _ => b)
  rw [arc_flow,arc_flow]
  refine Finset.sum_le_sum fun s _ => ?_
  split
  · apply Finset.prod_le_prod
    · intro e _
      simp only [FourierFlow.modeWeight,w]
      split_ifs <;> linarith
    · intro e _
      simp only [FourierFlow.modeWeight,w]
      split_ifs <;> linarith
  exact le_rfl

end TongWorld
end


/-! # Deterministic pressure above the forest value

An arc of length 2a costs a factor a/π at every constrained vertex.
Only the vertices incident to the chosen subgraph need be constrained.
-/

noncomputable section
namespace TongWorld
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {n j : ℕ} {b a : ℝ} {E H : Finset (CircleGraphEdge n)}

private def arcBox (S : Finset (Fin n)) (a : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => if i ∈ S then Ioc (0:ℝ) (2*a) else Set.univ

private theorem arcBox_measurable (S : Finset (Fin n)) (a : ℝ) :
    MeasurableSet (arcBox S a) := by
  apply MeasurableSet.univ_pi
  intro i
  split
  · exact measurableSet_Ioc
  · exact MeasurableSet.univ

private theorem arcBox_mass (S : Finset (Fin n)) (ha : 0 < a) (ha' : a < Real.pi / 4) :
    (circleProduct n).real (arcBox S a) = (a / Real.pi)^S.card := by
  have hsub : Ioc (0:ℝ) (2*a) ⊆ Ioc 0 (2*Real.pi) :=
    fun _ hx => ⟨hx.1,hx.2.trans (by linarith)⟩
  have hm : μ_circle (Ioc (0:ℝ) (2*a)) = ENNReal.ofReal (a / Real.pi) := by
    rw [μ_circle, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub, Real.volume_Ioc, sub_zero, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * Real.pi))]
    congr 1
    ring
  rw [Measure.real,circleProduct,arcBox,Measure.pi_pi]
  have he (i : Fin n) : μ_circle (if i ∈ S then Ioc (0:ℝ) (2*a) else Set.univ) =
      if i ∈ S then ENNReal.ofReal (a / Real.pi) else 1 := by
    split <;> simp [hm]
  simp only [he,Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ a / Real.pi)]

private theorem edge_on_arc {x y : ℝ} (ha' : a < Real.pi / 4)
    (hx : x ∈ Ioc (0:ℝ) (2*a)) (hy : y ∈ Ioc (0:ℝ) (2*a)) :
    Real.cos (2*a) ≤ Real.cos (x-y) := by
  rw [← Real.cos_abs (x-y)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    (abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hy.1,hx.2]⟩)

/-- A chosen subgraph pays the arc cost only on its vertex set. -/
theorem shiftedPartition_arc (he : H ⊆ E) (S : Finset (Fin n))
    (hs : ∀ e ∈ H, e.val.1 ∈ S ∧ e.val.2 ∈ S)
    (hj : 0 < j) (hb : 0 ≤ b) (hb' : b ≤ 1) (ha : 0 < a) (ha' : a < Real.pi / 4) :
    (a / Real.pi)^S.card * (1 + b * Real.cos (2*a))^H.card ≤ shiftedPartition E j b := by
  refine le_trans ?_ (shiftedPartition_subgraph he j hb)
  rw [shiftedPartition_harmonic H hj b, ← arcBox_mass S ha ha']
  let z := 1 + b * Real.cos (2*a)
  have hz : 0 ≤ z := by
    have hcos : 0 ≤ Real.cos (2*a) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
    exact add_nonneg zero_le_one (mul_nonneg hb hcos)
  have hm := arcBox_measurable S a
  have hi : Integrable ((arcBox S a).indicator (fun _ => z^H.card)) (circleProduct n) :=
    (integrable_const _).indicator hm
  have hle : (arcBox S a).indicator (fun _ => z^H.card) ≤ shiftedWeight H 1 b := by
    intro θ
    by_cases hθ : θ ∈ arcBox S a
    · have hmem (i : Fin n) (hi : i ∈ S) : θ i ∈ Ioc 0 (2*a) := by
        simpa only [if_pos hi] using (hθ i (Set.mem_univ i))
      rw [Set.indicator_of_mem hθ]
      change z^H.card ≤ ∏ e ∈ H, shiftedEdge 1 b θ e
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun e _ => hz) fun e h => ?_
      obtain ⟨hx,hy⟩ := hs e h
      simp only [shiftedEdge,Nat.cast_one,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (edge_on_arc ha' (hmem _ hx) (hmem _ hy)) hb)
    rw [Set.indicator_of_not_mem hθ]
    exact (shiftedWeight_mem hb hb' H 1 θ).1
  have hbound := integral_mono hi (shiftedWeight_integrable hb hb' H 1) hle
  rw [integral_indicator_const _ hm,smul_eq_mul] at hbound
  exact hbound

theorem log_shiftedPartition_arc (he : H ⊆ E) (S : Finset (Fin n))
    (hs : ∀ e ∈ H, e.val.1 ∈ S ∧ e.val.2 ∈ S)
    (hj : 0 < j) (hb : 0 ≤ b) (hb' : b ≤ 1) (ha : 0 < a) (ha' : a < Real.pi / 4) :
    H.card * Real.log (1+b*Real.cos (2*a)) - S.card * Real.log (Real.pi/a) ≤
      Real.log (shiftedPartition E j b) := by
  have hcos : 0 ≤ Real.cos (2*a) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
  have ht := Real.log_le_log (by positivity)
    (shiftedPartition_arc he S hs hj hb hb' ha ha')
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div ha.ne' Real.pi_pos.ne'] at ht
  rw [Real.log_div Real.pi_pos.ne' ha.ne']
  linarith only [ht]

theorem shiftedPartition_sixth (E : Finset (CircleGraphEdge n))
    (hj : 0 < j) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (1 / 6:ℝ)^n * (1 + b/2)^E.card ≤ shiftedPartition E j b := by
  have h := shiftedPartition_arc (Finset.Subset.refl E) Finset.univ
    (fun _ _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩) hj hb hb'
    (show 0 < Real.pi/6 by positivity) (by linarith [Real.pi_pos])
  rw [Finset.card_univ,Fintype.card_fin,
    show Real.pi / 6 / Real.pi = 1 / 6 by field_simp [Real.pi_pos.ne']; ring,
    show 2 * (Real.pi / 6) = Real.pi / 3 by ring,Real.cos_pi_div_three,
    ← div_eq_mul_one_div b 2] at h
  exact h

theorem log_shiftedPartition_sixth (E : Finset (CircleGraphEdge n))
    (hj : 0 < j) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    E.card * Real.log (1+b/2) - n * Real.log 6 ≤ Real.log (shiftedPartition E j b) := by
  have h := Real.log_le_log (by positivity) (shiftedPartition_sixth E hj hb hb')
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,one_div,
    Real.log_inv] at h
  linarith only [h]

theorem shiftedPartition_ceiling (E : Finset (CircleGraphEdge n)) (j : ℕ)
    (hb : 0 ≤ b) (hb' : b ≤ 1) : shiftedPartition E j b ≤ 2^E.card := by
  have h := integral_mono (shiftedWeight_integrable hb hb' E j)
    (integrable_const ((2:ℝ)^E.card)) (fun θ => (shiftedWeight_mem hb hb' E j θ).2)
  simpa [shiftedPartition] using h

end TongWorld
end


/-! # Suppression of small amplitudes at high density -/

noncomputable section
namespace TongWorld
open MeasureTheory Filter Topology

variable {n M j : ℕ} {γ b r : ℝ}

def lowAmplitude (n j : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {θ | Real.sqrt (harmonicPower j θ) ≤ r}

theorem measurableSet_lowAmplitude (n j : ℕ) (r : ℝ) :
    MeasurableSet (lowAmplitude n j r) :=
  measurableSet_le (harmonicPower_continuous j).sqrt.measurable measurable_const

def lowGibbs (E : Finset (CircleGraphEdge n)) (j : ℕ) (b r : ℝ) : ℝ :=
  graphGibbs E j b ((lowAmplitude n j r).indicator (fun _ => 1))

def lowMean (n M j : ℕ) (b r : ℝ) : ℝ :=
  finiteMean (fun G : CircleGraphEnsemble n M => lowGibbs G.val j b r)

theorem lowGibbs_eq (E : Finset (CircleGraphEdge n)) (j : ℕ) (b r : ℝ) :
    lowGibbs E j b r = (∫ θ in lowAmplitude n j r, shiftedWeight E j b θ ∂circleProduct n) /
      shiftedPartition E j b := by
  unfold lowGibbs graphGibbs
  rw [← integral_indicator (measurableSet_lowAmplitude n j r)]
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  by_cases h : θ ∈ lowAmplitude n j r <;> simp [h]

theorem lowGibbs_nonneg (E : Finset (CircleGraphEdge n)) (j : ℕ) (r : ℝ)
    (hb : 0 ≤ b) (hb' : b ≤ 1) : 0 ≤ lowGibbs E j b r := by
  rw [lowGibbs_eq]
  exact div_nonneg (integral_nonneg fun θ => (shiftedWeight_mem hb hb' E j θ).1)
    (zero_le_one.trans (shiftedPartition_ge_one E j hb))

private def lowNumerator (n M j : ℕ) (b r : ℝ) : ℝ :=
  finiteMean (fun G : CircleGraphEnsemble n M =>
    ∫ θ in lowAmplitude n j r, shiftedWeight G.val j b θ ∂circleProduct n)

private theorem lowNumerator_eq (j : ℕ) (hb : 0 ≤ b) (hb' : b ≤ 1) (r : ℝ) :
    let F (θ : Fin n → ℝ) := finiteMean (fun G : CircleGraphEnsemble n M =>
      shiftedWeight G.val j b θ)
    IntegrableOn F (lowAmplitude n j r) (circleProduct n) ∧
      (∫ θ in lowAmplitude n j r, F θ ∂circleProduct n) = lowNumerator n M j b r :=
  integral_finiteMean (μ := (circleProduct n).restrict (lowAmplitude n j r))
    (fun G : CircleGraphEnsemble n M => shiftedWeight G.val j b)
    (fun G => (shiftedWeight_integrable hb hb' G.val j).integrableOn)

private theorem lowNumerator_upper (hn : 0 < n) (j : ℕ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (r : ℝ) : lowNumerator n M j b r ≤ (1+b*r^2)^M := by
  obtain ⟨hi,he⟩ := lowNumerator_eq (n:=n) (M:=M) j hb hb' r
  rw [← he]
  refine le_trans (b := ∫ _ in lowAmplitude n j r, (1+b*r^2)^M ∂circleProduct n) ?_ ?_
  · apply integral_mono_ae hi (integrable_const _)
    filter_upwards [ae_restrict_mem (measurableSet_lowAmplitude n j r)] with θ hθ
    have hl : Real.sqrt (harmonicPower j θ) ≤ r := hθ
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
    rw [Real.sq_sqrt (harmonicPower_mem j θ).1] at hpow
    refine (sparse_maclaurin hn hb hb' j θ).trans ?_
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hb (harmonicPower_mem j θ).1))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hb)) _
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) measureReal_le_one

/-- Finite-size exponential bound. The common partition floor is kept
inside the average over uniform simple graphs with exactly M edges. -/
theorem arc_gibbs_bound (hn : 0 < n) (hj : 0 < j) (hb : 0 ≤ b) (hb' : b ≤ 1) (r : ℝ) :
    lowMean n M j b r ≤ Real.exp (M * Real.log (1 + b*r^2) -
      (M * Real.log (1+b/2) - n * Real.log 6)) := by
  let D := (M:ℝ) * Real.log (1+b/2) - n * Real.log 6
  have h (G : CircleGraphEnsemble n M) :
      Real.exp D * lowGibbs G.val j b r ≤
        ∫ θ in lowAmplitude n j r, shiftedWeight G.val j b θ ∂circleProduct n := by
    have hp := zero_lt_one.trans_le (shiftedPartition_ge_one G.val j hb)
    have hl : D ≤ Real.log (shiftedPartition G.val j b) := by
      simpa only [G.property,D] using log_shiftedPartition_sixth G.val hj hb hb'
    refine le_trans (mul_le_mul_of_nonneg_right ((Real.le_log_iff_exp_le hp).mp hl)
      (lowGibbs_nonneg G.val j r hb hb')) ?_
    rw [lowGibbs_eq,mul_div_cancel₀ _ hp.ne']
  rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by positivity),le_div_iff₀ (Real.exp_pos _),
    mul_comm,lowMean,← finiteMean_const_mul]
  exact (finiteMean_mono h).trans (lowNumerator_upper hn j hb hb' r)

/-- The low-amplitude event has at least half the Haar mass at sufficiently large sizes. -/
theorem lowAmplitude_mass (hn : 0 < n) (hj : 0 < j) (hr : 0 < r) (hsize : 8 ≤ n*r^2) :
    (1:ℝ)/2 ≤ (circleProduct n).real (lowAmplitude n j r) := by
  have hi : Integrable (harmonicPower j) (circleProduct n) :=
    (integrable_const (1:ℝ)).mono' (harmonicPower_continuous j).aestronglyMeasurable
      (Eventually.of_forall fun θ => by
        obtain ⟨hl,hu⟩ := harmonicPower_mem j θ
        rwa [Real.norm_eq_abs, abs_of_nonneg hl])
  have hfour : (∫ θ, (n:ℝ)*harmonicPower j θ ∂circleProduct n) ≤ 4 := by
    simpa [harmonicWeight] using harmonicWeight_susceptibility (M:=0) hn hj
      (le_refl (0:ℝ)) (le_refl (0:ℝ)) (by simp) (by simp)
  let L := (n:ℝ)*r^2
  let S := lowAmplitude n j r
  have hmeas := measurableSet_lowAmplitude n j r
  have hi₁ : Integrable (S.indicator (fun _ => L)) (circleProduct n) :=
    (integrable_const _).indicator hmeas
  have hi₂ := hi.const_mul (n:ℝ)
  have hle (θ : Fin n → ℝ) : L ≤ S.indicator (fun _ => L) θ + (n:ℝ)*harmonicPower j θ := by
    by_cases hθ : θ ∈ S
    · rw [Set.indicator_of_mem hθ]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (harmonicPower_mem j θ).1)
    rw [Set.indicator_of_not_mem hθ,zero_add]
    have ht : r ≤ Real.sqrt (harmonicPower j θ) := le_of_not_ge hθ
    have hpow := pow_le_pow_left₀ hr.le ht 2
    rw [Real.sq_sqrt (harmonicPower_mem j θ).1] at hpow
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hl := integral_mono (integrable_const L) (hi₁.add hi₂) hle
  simp only [Pi.add_apply] at hl
  rw [integral_add hi₁ hi₂, integral_indicator_const _ hmeas,smul_eq_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at hl
  apply le_of_mul_le_mul_right _ (show 0 < L by unfold L; positivity)
  change 8 ≤ L at hsize
  linarith only [hl,hfour,hsize]

/-- A lower bound also keeps the real logarithm well-defined, even if b=1. -/
theorem arc_gibbs_positive_bound (hj : 0 < j) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hr : 0 < r) (hγ : 0 ≤ γ) (hn : 4*(1+2*γ) ≤ n) (hsize : 8 ≤ n*r^2)
    (hM : (M:ℝ) ≤ γ*n) :
    (Real.exp (-4*γ*(1+2*γ))/2) / 2^M ≤ lowMean n M j b r := by
  let D := Real.exp (-4*γ*(1+2*γ))
  have hD : 0 < D := Real.exp_pos _
  have hp : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have hm := lowAmplitude_mass hp hj hr hsize
  have hnum : D/2 ≤ lowNumerator n M j b r := by
    obtain ⟨hi,he⟩ := lowNumerator_eq (n:=n) (M:=M) j hb hb' r
    rw [← he]
    refine le_trans (b:=∫ _ in lowAmplitude n j r, D ∂circleProduct n) ?_ ?_
    · rw [setIntegral_const,smul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hm hD.le]
    refine integral_mono (integrable_const _) hi fun θ => ?_
    refine le_trans (b:=D * harmonicWeight j M b θ) ?_
      (mean_shiftedWeight_lower hγ hM hn hb hb' j θ)
    exact le_mul_of_one_le_right hD.le (one_le_pow₀ (le_add_of_nonneg_right
      (mul_nonneg hb (harmonicPower_mem j θ).1)))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^M),mul_comm (lowMean n M j b r),lowMean,← finiteMean_const_mul]
  refine hnum.trans (finiteMean_mono fun G => ?_)
  have hc := shiftedPartition_ceiling G.val j hb hb'
  rw [G.property] at hc
  have hp' := zero_lt_one.trans_le (shiftedPartition_ge_one G.val j hb)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (lowGibbs_nonneg G.val j r hb hb'))
  rw [lowGibbs_eq,mul_div_cancel₀ _ hp'.ne']

end TongWorld
end


/-! # The high-density arc certificate for arbitrary sequences of edge counts -/

noncomputable section
namespace TongWorld
open MeasureTheory Filter Topology

variable {j : ℕ} {γ b r : ℝ} {M : ℕ → ℕ}

def arcPressure (γ b : ℝ) := γ * Real.log (1 + b / 2) - Real.log 6

def arcGap (γ b r : ℝ) := arcPressure γ b - γ * Real.log (1 + b * r^2)

/-- Every deterministic sequence with this limiting edge density obeys
the same lower bound on the shifted intensive log partition. -/
theorem arc_pressure_liminf (E : ∀ n, Finset (CircleGraphEdge n))
    (hM : Tendsto (fun n => ((E n).card : ℝ) / n) atTop (𝓝 γ))
    (hj : 0 < j) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    arcPressure γ b ≤ liminf (fun n => Real.log (shiftedPartition (E n) j b) / n) atTop := by
  have hlow := (hM.mul_const (Real.log (1+b/2))).sub_const (Real.log 6)
  have hupp := hM.mul_const (Real.log 2)
  have hco : IsCoboundedUnder (· ≥ ·) atTop
      (fun n => Real.log (shiftedPartition (E n) j b) / n) := by
    refine isCoboundedUnder_ge_of_eventually_le _ (x := γ*Real.log 2 + 1) ?_
    filter_upwards [hupp.eventually (gt_mem_nhds (lt_add_one _))] with n h
    have he := Real.log_le_log (zero_lt_one.trans_le (shiftedPartition_ge_one (E n) j hb))
      (shiftedPartition_ceiling (E n) j hb hb')
    rw [Real.log_pow] at he
    refine (div_le_div_of_nonneg_right he (Nat.cast_nonneg n)).trans ?_
    rw [← div_mul_eq_mul_div]
    exact h.le
  refine hlow.liminf_eq.ge.trans (liminf_le_liminf ?_ hlow.isBoundedUnder_ge hco)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  apply (le_div_iff₀ hn').mpr
  refine le_trans ?_ (log_shiftedPartition_sixth (E n) hj hb hb')
  exact le_of_eq (by field_simp)

private theorem arc_rate_limit (hM : Tendsto (fun n => (M n:ℝ) / n) atTop (𝓝 γ))
    (b r : ℝ) :
    Tendsto (fun n => (M n:ℝ)/n * Real.log (1+b*r^2) -
      ((M n:ℝ)/n * Real.log (1+b/2) - Real.log 6)) atTop (𝓝 (-arcGap γ b r)) := by
  unfold arcGap arcPressure
  rw [neg_sub]
  exact (hM.mul_const _).sub ((hM.mul_const _).sub_const _)

/-- Any exponent strictly below the predicted gap gives eventual exponential decay. -/
theorem arc_gibbs_exponential (hM : Tendsto (fun n => (M n:ℝ) / n) atTop (𝓝 γ))
    (hj : 0 < j) (hb : 0 ≤ b) (hb' : b ≤ 1) {c : ℝ} (hc : c < arcGap γ b r) :
    ∀ᶠ n in atTop, lowMean n (M n) j b r ≤ Real.exp (-c*n) := by
  filter_upwards [(arc_rate_limit hM b r).eventually (gt_mem_nhds (neg_lt_neg hc)),
    eventually_gt_atTop 0] with n hh hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine (arc_gibbs_bound hn hj hb hb' r).trans (Real.exp_le_exp.mpr ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh.le hn'.le)
  exact le_of_eq (by field_simp)

private theorem arc_gibbs_logs (hM : Tendsto (fun n => (M n:ℝ) / n) atTop (𝓝 γ))
    (hγ : 0 ≤ γ) (hj : 0 < j) (hb : 0 ≤ b) (hb' : b ≤ 1) (hr : 0 < r) :
    ∃ C : ℝ, ∀ᶠ n in atTop, 0 < lowMean n (M n) j b r ∧
      C ≤ Real.log (lowMean n (M n) j b r) / n := by
  let g := γ+1
  have hg : 0 ≤ g := by unfold g; positivity
  let d := -4*g*(1+2*g) - Real.log 2
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hd : d ≤ 0 := sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hg) (by positivity)).trans htwo)
  refine ⟨d - g * Real.log 2,?_⟩
  have hs : ∀ᶠ n : ℕ in atTop, 8 / r^2 ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hs,sparse_size_eventually g,hM.eventually (gt_mem_nhds (lt_add_one γ)),
    eventually_ge_atTop 1] with n hs hn hMn hp
  have hp' : (1:ℝ) ≤ n := by exact_mod_cast hp
  have hpos := zero_lt_one.trans_le hp'
  have hM' : (M n:ℝ) ≤ g*n := (div_le_iff₀ hpos).mp hMn.le
  have hl := arc_gibbs_positive_bound hj hb hb' hr hg hn ((div_le_iff₀ (by positivity)).mp hs) hM'
  refine ⟨lt_of_lt_of_le (by positivity) hl,?_⟩
  have hlog := Real.log_le_log (by positivity) hl
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_div (by positivity) (by positivity),Real.log_exp] at hlog
  change d - (M n:ℝ) * Real.log 2 ≤ _ at hlog
  rw [le_div_iff₀ hpos]
  linarith only [hlog,mul_le_mul_of_nonpos_left hp' hd,mul_le_mul_of_nonneg_right hM' htwo]

/-- The rate bound for the actual graph average uses the real logarithm.
The lower estimate above justifies its use also at the endpoint b=1. -/
theorem arc_gibbs_limsup (hM : Tendsto (fun n => (M n:ℝ) / n) atTop (𝓝 γ))
    (hγ : 0 ≤ γ) (hj : 0 < j) (hb : 0 ≤ b) (hb' : b ≤ 1) (hr : 0 < r)
    (hrate : γ * Real.log (1+b*r^2) < arcPressure γ b) :
    limsup (fun n => Real.log (lowMean n (M n) j b r) / n) atTop ≤
      γ * Real.log (1+b*r^2) - arcPressure γ b ∧
    γ * Real.log (1+b*r^2) - arcPressure γ b < 0 := by
  refine ⟨?_,sub_neg.mpr hrate⟩
  obtain ⟨C,hC⟩ := arc_gibbs_logs hM hγ hj hb hb' hr
  have ht := arc_rate_limit hM b r
  rw [show γ * Real.log (1+b*r^2) - arcPressure γ b = -arcGap γ b r by
    unfold arcGap; rw [neg_sub]]
  refine le_trans (limsup_le_limsup ?_ (isCoboundedUnder_le_of_eventually_le _ (x:=C)
    (hC.mono fun _ hn => hn.2)) ht.isBoundedUnder_le) ht.limsup_eq.le
  filter_upwards [hC,eventually_gt_atTop 0] with n h hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn']
  refine ((Real.log_le_iff_le_exp h.1).mpr (arc_gibbs_bound hn hj hb hb' r)).trans ?_
  exact le_of_eq (by field_simp)

/-- Almost sure suppression at any fixed rate below the gap under an
arbitrary coupling whose marginal graph draws are uniform. -/
theorem arc_gibbs_ae (hM : Tendsto (fun n => (M n:ℝ) / n) atTop (𝓝 γ))
    (hj : 0 < j) (hb : 0 ≤ b) (hb' : b ≤ 1) {c : ℝ} (hc : c < arcGap γ b r)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : ℕ → Ω → ℝ)
    (hP : ∀ᶠ n in atTop, ∃ G : Ω → CircleGraphEnsemble n (M n),
      (∀ g, MeasurableSet {ω | G ω = g} ∧
        μ.real {ω | G ω = g} = 1 / (Fintype.card (CircleGraphEnsemble n (M n)) : ℝ)) ∧
      ∀ ω, P n ω = lowGibbs (G ω).val j b r) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, P n ω < Real.exp (-c*n) := by
  obtain ⟨s,hcs,hs⟩ := exists_between hc
  have hexp := arc_gibbs_exponential hM hj hb hb' hs
  let S (n : ℕ) := {ω | Real.exp (-c*n) ≤ P n ω}
  have hsummable : Summable (fun n : ℕ => Real.exp (-(s-c)*n)) := by
    simpa only [pow_zero,one_mul] using
      Real.summable_pow_mul_exp_neg_nat_mul 0 (sub_pos.mpr hcs)
  have hsum : Summable (fun n : ℕ => μ.real (S n)) := by
    refine Summable.of_norm_bounded_eventually_nat _ hsummable ?_
    filter_upwards [hP,hexp] with n hn he
    obtain ⟨G,hG,hg⟩ := hn
    have hp : ∀ ω, 0 ≤ P n ω := fun ω => by
      rw [hg]; exact lowGibbs_nonneg _ j r hb hb'
    have hi := finiteMean_integral μ G hG (fun g => lowGibbs g.val j b r)
    have heq : (fun ω => lowGibbs (G ω).val j b r) = P n := funext fun ω => (hg ω).symm
    rw [heq] at hi
    rw [Real.norm_of_nonneg measureReal_nonneg,
      show -(s-c)*(n:ℝ) = -s*n - -c*n by ring,Real.exp_sub,
      le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hp) hi.1 _).trans
      (hi.2.le.trans he)
  have ht := (ENNReal.tsum_coe_ne_top_iff_summable_coe
    (f := fun n => (μ (S n)).toNNReal)).mpr hsum
  simp only [ENNReal.coe_toNNReal (measure_ne_top μ _)] at ht
  filter_upwards [ae_eventually_not_mem (s:=S) (μ:=μ) ht] with ω hω
  exact hω.mono fun n hn => lt_of_not_ge hn

end TongWorld
end
