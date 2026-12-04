import TongWorld.FourierFlowConservation
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Mean-field law unification and the configuration-marginalized coupling -/

namespace TongWorld

open Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

def β_eff (b : ℝ) : ℝ := Real.log (1 + b^2/2)

def pairBubblePartition (j₁ j₂ : ℕ) (b₁ b₂ : ℝ) : ℝ :=
  heteroPartition 2 parallelEdges ![j₁,j₂] ![b₁,b₂]

theorem marginalized_pair_bubble_exact {j₁ j₂ : ℕ} (h₁ : 0 < j₁) (h₂ : 0 < j₂) (b₁ b₂ : ℝ) :
    pairBubblePartition j₁ j₂ b₁ b₂ = (1/4) * (1 + if j₁ = j₂ then b₁*b₂/2 else 0) := by
  have hE : (fun e : Fin 2 => if e = 1 then (parallelEdges e).swap else parallelEdges e) =
      cycleEdges 2 := by
    funext e
    fin_cases e <;> decide
  have horient := fourier_flow_orientation_invariant parallelEdges ![j₁,j₂] ![b₁,b₂]
    (fun e => decide (e = (1 : Fin 2)))
  simp only [decide_eq_true_eq, hE] at horient
  have hJ : ∀ e : Fin 2, 0 < (![j₁,j₂] : Fin 2 → ℕ) e := by
    intro e
    fin_cases e <;> assumption
  have hconst : (∀ i k : Fin 2, (![j₁,j₂] : Fin 2 → ℕ) i = ![j₁,j₂] k) ↔ j₁ = j₂ := by
    constructor
    · exact fun h => h 0 1
    · intro h i k
      fin_cases i <;> fin_cases k <;> simp [h]
  unfold pairBubblePartition
  rw [← horient, hetero_cycle_law_agreement (by decide : 2 ≤ 2) _ _ hJ, if_congr hconst rfl rfl]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs <;> ring

theorem marginalized_pair_effective_potts_coupling {j₁ j₂ : ℕ}
    (h₁ : 0 < j₁) (h₂ : 0 < j₂) {b : ℝ} (hb : 0 < b) :
    0 < β_eff b ∧
      pairBubblePartition j₁ j₂ b b = (1/4) * Real.exp (β_eff b * (if j₁ = j₂ then 1 else 0)) := by
  refine ⟨Real.log_pos (by linarith [sq_pos_of_pos hb]), ?_⟩
  rw [marginalized_pair_bubble_exact h₁ h₂]
  split_ifs
  · rw [mul_one, β_eff, Real.exp_log (by positivity), pow_two]
  · simp

/-- Independent angular variables for each pair check give a Gibbs weight whose
coupling comes from the continuous pair integral. -/
theorem marginalized_independent_bubbles {M : ℕ} (j₁ j₂ : Fin M → ℕ)
    (h₁ : ∀ e, 0 < j₁ e) (h₂ : ∀ e, 0 < j₂ e) {b : ℝ} (hb : 0 < b) :
    (∫ θ : Fin M → Fin 2 → ℝ,
      ∏ e, localKernel (j₁ e) b (θ e 0) (θ e 1) *
        localKernel (j₂ e) b (θ e 0) (θ e 1)
      ∂MeasureTheory.Measure.pi (fun _ : Fin M => μ_prod 2)) =
    (1/4)^M * Real.exp (β_eff b * (((Finset.univ.filter fun e => j₁ e = j₂ e).card : ℕ) : ℝ)) := by
  classical
  letI : MeasureTheory.MeasureSpace (Fin 2 → ℝ) := ⟨μ_prod 2⟩
  letI : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → ℝ)) :=
    inferInstanceAs (MeasureTheory.IsProbabilityMeasure (μ_prod 2))
  let f (e : Fin M) (θ : Fin 2 → ℝ) := localKernel (j₁ e) b (θ 0) (θ 1) *
    localKernel (j₂ e) b (θ 0) (θ 1)
  change (∫ θ : Fin M → Fin 2 → ℝ, ∏ e, f e (θ e)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod (Fin M) f]
  have he (e : Fin M) : (∫ θ, f e θ) = pairBubblePartition (j₁ e) (j₂ e) b b := by
    change (∫ θ, f e θ ∂μ_prod 2) = _
    simp [f, pairBubblePartition, heteroPartition, Fin.prod_univ_two, parallelEdges]
  simp_rw [he, (marginalized_pair_effective_potts_coupling (h₁ _) (h₂ _) hb).2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum]
  congr 3
  exact_mod_cast (Finset.sum_boole (fun e => j₁ e = j₂ e) Finset.univ)

theorem binary_overlap_critical_value {b : ℝ} (hb : 0 < b) (γ : ℝ) :
    γ * β_eff b ≤ 2 ↔ γ ≤ 2 / β_eff b :=
  (le_div_iff₀ (Real.log_pos (by linarith [sq_pos_of_pos hb]))).symm

theorem noise_breaks_law_unification_symmetry {σ : ℝ} (hσ : 0 < σ) {j : ℕ} (hj : 1 < j) :
    β_eff (attenuation j σ) < β_eff (attenuation 1 σ) := by
  have hj' : (1 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hab : attenuation j σ < attenuation 1 σ := by
    unfold attenuation
    apply Real.exp_lt_exp.mpr
    push_cast
    have hs : (1 : ℝ)^2 < (j : ℝ)^2 := by gcongr
    linarith only [mul_lt_mul_of_pos_right hs (sq_pos_of_pos hσ)]
  unfold β_eff
  apply Real.log_lt_log (by positivity)
  have ha : 0 < attenuation j σ := Real.exp_pos _
  gcongr

def pottsFreeEnergy (Q : ℕ) (J : ℝ) (p : Fin Q → ℝ) : ℝ :=
  (J/2) * (∑ k, (p k)^2) - ∑ k, p k * Real.log (p k) - Real.log Q

def pottsSingleProfile (Q : ℕ) (s : ℝ) (k : Fin Q) : ℝ :=
  if k.val = 0 then s else (1-s)/((Q : ℝ)-1)

def pottsSingleFreeEnergy (Q : ℕ) (J s : ℝ) : ℝ :=
  pottsFreeEnergy Q J (pottsSingleProfile Q s)

private theorem pottsSingle_formula {Q : ℕ} (hQ : 1 < Q) (J s : ℝ) :
    pottsSingleFreeEnergy Q J s =
      (J/2) * (s^2 + (1-s)^2/((Q : ℝ)-1)) -
        s*Real.log s - (1-s)*Real.log ((1-s)/((Q : ℝ)-1)) - Real.log Q := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q+2 := ⟨Q-2, by omega⟩
  have hne : ((q : ℝ)+2)-1 ≠ 0 := by
    have hq : (0 : ℝ) ≤ q := by positivity
    linarith
  simp only [pottsSingleFreeEnergy, pottsFreeEnergy, Fin.sum_univ_succ, pottsSingleProfile,
    Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp [hne]
  <;> ring

private def binaryPottsSlope (J s : ℝ) : ℝ :=
  J * (2*s-1) + Real.log (1-s) - Real.log s

private theorem binaryPotts_deriv (J : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (pottsSingleFreeEnergy 2 J) (binaryPottsSlope J s) s := by
  have h₀ : s ≠ 0 := hs.1.ne'
  have h₁ : 1-s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hd := hasDerivAt_id s
  have hd' := (hasDerivAt_const s (1 : ℝ)).sub hd
  have h := (((((hd.pow 2).add (hd'.pow 2)).const_mul (J/2)).sub
    (hd.mul (hd.log h₀))).sub (hd'.mul (hd'.log h₁))).sub
    (hasDerivAt_const s (Real.log 2))
  convert h using 1
  · funext x
    norm_num [pottsSingle_formula (by decide : 1 < (2 : ℕ))]
  · dsimp [binaryPottsSlope]
    field_simp
    <;> ring

private theorem binarySlope_deriv (J : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (binaryPottsSlope J) (2*J - 1/(1-s) - 1/s) s := by
  have hd := hasDerivAt_id s
  have hd' := (hasDerivAt_const s (1 : ℝ)).sub hd
  have h := (((hd.const_mul 2).sub (hasDerivAt_const s (1 : ℝ))).const_mul J).add
    (hd'.log (sub_pos.mpr hs.2).ne')
  convert h.sub (hd.log hs.1.ne') using 1
  dsimp
  ring

private theorem binaryPotts_continuous (J : ℝ) : Continuous (pottsSingleFreeEnergy 2 J) := by
  have hl := Real.continuous_mul_log
  have hc : Continuous (fun x : ℝ => 1-x) := continuous_const.sub continuous_id
  have h : Continuous (fun x : ℝ => (J/2)*(x^2+(1-x)^2) -
      x*Real.log x - (1-x)*Real.log (1-x) - Real.log 2) :=
    (((continuous_const.mul ((continuous_id.pow 2).add (hc.pow 2))).sub hl).sub
      (hl.comp hc)).sub continuous_const
  convert h using 1
  funext x
  norm_num [pottsSingle_formula (by decide : 1 < (2 : ℕ))]

theorem potts_q2_critical_threshold (J : ℝ) :
    (J ≤ 2 → ∀ s ∈ Ioc (1/2 : ℝ) 1,
      pottsSingleFreeEnergy 2 J s < pottsSingleFreeEnergy 2 J (1/2)) ∧
    (2 < J → ∀ᶠ s in 𝓝[>] (1/2 : ℝ),
      pottsSingleFreeEnergy 2 J (1/2) < pottsSingleFreeEnergy 2 J s) := by
  have hz : binaryPottsSlope J (1/2) = 0 := by
    unfold binaryPottsSlope
    rw [show (1 : ℝ)-1/2=1/2 by ring]
    ring
  constructor
  · intro hJ
    have hneg (x : ℝ) (hx : x ∈ Ioo (1/2 : ℝ) 1) : binaryPottsSlope J x < 0 := by
      have hmono : StrictAntiOn (binaryPottsSlope J) (Ico (1/2 : ℝ) 1) := by
        apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
        · intro y hy
          exact (binarySlope_deriv J ⟨by linarith [hy.1], hy.2⟩).continuousAt.continuousWithinAt
        · intro y hy
          rw [interior_Ico] at hy
          have hy₀ : 0 < y := by linarith [hy.1]
          have hy₁ : 0 < 1-y := sub_pos.mpr hy.2
          rw [(binarySlope_deriv J ⟨hy₀,hy.2⟩).deriv]
          have hsq : 0 < (y-1/2)^2 := sq_pos_of_pos (sub_pos.mpr hy.1)
          have h : 4 < 1/(1-y) + 1/y := by
            rw [show 1/(1-y) + 1/y = 1/(y*(1-y)) by field_simp; ring]
            exact (lt_div_iff₀ (mul_pos hy₀ hy₁)).mpr (by nlinarith only [hsq])
          linarith
      simpa only [hz] using hmono (show 1/2 ∈ Ico (1/2 : ℝ) 1 by norm_num)
        (show x ∈ Ico (1/2 : ℝ) 1 from ⟨hx.1.le,hx.2⟩) hx.1
    have hmono : StrictAntiOn (pottsSingleFreeEnergy 2 J) (Icc (1/2 : ℝ) 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (binaryPotts_continuous J).continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(binaryPotts_deriv J ⟨by linarith [hx.1],hx.2⟩).deriv]
      exact hneg x hx
    exact fun s hs => hmono (by norm_num) ⟨hs.1.le,hs.2⟩ hs.1
  · intro hJ
    have hd := binarySlope_deriv J (s := 1/2) (by norm_num)
    have hs : 0 < 2*J - 1/(1-(1/2 : ℝ)) - 1/(1/2 : ℝ) := by norm_num; linarith
    have hpos : ∀ᶠ s in 𝓝[>] (1/2 : ℝ), 0 < binaryPottsSlope J s ∧ s < 1 := by
      have he := (tendsto_order.mp
        ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE _))).1 0 hs
      have hlt : ∀ᶠ s in 𝓝[>] (1/2 : ℝ), s < 1 :=
        nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
      filter_upwards [he, self_mem_nhdsWithin, hlt] with s h hs' hlt'
      have hs₀ : 0 < s - 1/2 := sub_pos.mpr hs'
      simp only [slope_fun_def_field, hz, sub_zero] at h
      exact ⟨(div_pos_iff_of_pos_right hs₀).mp h, hlt'⟩
    obtain ⟨δ, hδ, hδ'⟩ :=
      (mem_nhdsGT_iff_exists_Ioo_subset' (show (1/2 : ℝ) < 1 by norm_num)).mp hpos
    have hmono : StrictMonoOn (pottsSingleFreeEnergy 2 J) (Icc (1/2 : ℝ) δ) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (binaryPotts_continuous J).continuousOn
      intro s hs'
      rw [interior_Icc] at hs'
      rw [(binaryPotts_deriv J ⟨by linarith [hs'.1], (hδ' hs').2⟩).deriv]
      exact (hδ' hs').1
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs'
    exact hmono ⟨le_rfl,hδ.le⟩ ⟨hs'.1.le,hs'.2.le⟩ hs'.1

def pottsCriticalCoupling (Q : ℕ) : ℝ :=
  2*((Q : ℝ)-1)/((Q : ℝ)-2)*Real.log ((Q : ℝ)-1)

private theorem potts_ordered_uniform_gap {Q : ℕ} (hQ : 3 ≤ Q) (J : ℝ) :
    pottsSingleFreeEnergy Q J (((Q : ℝ)-1)/Q) - pottsSingleFreeEnergy Q J (1/Q) =
      ((Q : ℝ)-2)^2/(2*(Q : ℝ)*((Q : ℝ)-1)) * (J - pottsCriticalCoupling Q) := by
  have hQ' : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h₀ : 0 < (Q : ℝ) := by linarith
  have h₁ : 0 < (Q : ℝ)-1 := by linarith
  have h₂ : 0 < (Q : ℝ)-2 := by linarith
  rw [pottsSingle_formula (by omega), pottsSingle_formula (by omega)]
  have hu : (1-1/(Q : ℝ))/((Q : ℝ)-1) = 1/Q := by field_simp; ring
  have ho : (1-((Q : ℝ)-1)/Q)/((Q : ℝ)-1) = 1/((Q : ℝ)*((Q : ℝ)-1)) := by
    field_simp
    <;> ring
  rw [hu, ho, Real.log_div h₁.ne' h₀.ne', Real.log_div one_ne_zero (mul_pos h₀ h₁).ne',
    Real.log_mul h₀.ne' h₁.ne', Real.log_div one_ne_zero h₀.ne', Real.log_one]
  unfold pottsCriticalCoupling
  field_simp
  <;> ring

theorem potts_q_ge_3_exact_first_order_threshold {Q : ℕ} (hQ : 3 ≤ Q) (J : ℝ) :
    let ordered := pottsSingleFreeEnergy Q J (((Q : ℝ)-1)/Q)
    let uniform := pottsSingleFreeEnergy Q J (1/Q)
    (ordered = uniform ↔ J = pottsCriticalCoupling Q) ∧
    (uniform < ordered ↔ pottsCriticalCoupling Q < J) ∧
    (ordered < uniform ↔ J < pottsCriticalCoupling Q) := by
  dsimp
  have hQ' : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hpos : 0 < ((Q : ℝ)-2)^2/(2*(Q : ℝ)*((Q : ℝ)-1)) :=
    div_pos (sq_pos_of_pos (by linarith)) (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_zero, potts_ordered_uniform_gap hQ J, mul_eq_zero]
    simp [hpos.ne', sub_eq_zero]
  · rw [← sub_pos, potts_ordered_uniform_gap hQ J, mul_pos_iff_of_pos_left hpos, sub_pos]
  · rw [← sub_neg, potts_ordered_uniform_gap hQ J, mul_neg_iff, sub_neg]
    simp [hpos, not_lt.mpr hpos.le]

private theorem binary_slope_concave (K : ℝ) :
    StrictConcaveOn ℝ (Ico (1/2 : ℝ) 1) (binaryPottsSlope K) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ico _ _)
  · intro s hs
    exact (binarySlope_deriv K ⟨by linarith [hs.1],hs.2⟩).continuousAt.continuousWithinAt
  · rw [interior_Ico]
    intro x hx y hy hxy
    have hx₀ : 0 < x := by linarith [hx.1]
    have hy₀ : 0 < y := by linarith [hy.1]
    have hx₁ := sub_pos.mpr hx.2
    have hy₁ := sub_pos.mpr hy.2
    rw [(binarySlope_deriv K ⟨hx₀,hx.2⟩).deriv, (binarySlope_deriv K ⟨hy₀,hy.2⟩).deriv]
    have hxy' : y*(1-y) < x*(1-x) := by
      nlinarith only [mul_pos (sub_pos.mpr hxy) (show 0 < x+y-1 by linarith [hx.1,hy.1])]
    have hr := one_div_lt_one_div_of_lt (mul_pos hy₀ hy₁) hxy'
    have hrx : 1/(1-x) + 1/x = 1/(x*(1-x)) := by field_simp; ring
    have hry : 1/(1-y) + 1/y = 1/(y*(1-y)) := by field_simp; ring
    linarith

private theorem binary_two_stationary_maxima {K a : ℝ} (ha : 1/2 < a) (ha₁ : a < 1)
    (hza : binaryPottsSlope K a = 0) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    pottsSingleFreeEnergy 2 K s ≤ pottsSingleFreeEnergy 2 K a ∧
      (pottsSingleFreeEnergy 2 K s = pottsSingleFreeEnergy 2 K a ↔ s = a ∨ s = 1-a) := by
  let F := pottsSingleFreeEnergy 2 K
  have hz : binaryPottsSlope K (1/2) = 0 := by
    unfold binaryPottsSlope
    rw [show (1 : ℝ)-1/2=1/2 by ring]
    ring
  have hconc := binary_slope_concave K
  have hm₁ : StrictMonoOn F (Icc (1/2 : ℝ) a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (binaryPotts_continuous K).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(binaryPotts_deriv K ⟨by linarith [ht.1],ht.2.trans ha₁⟩).deriv]
    have hh := hconc.lt_on_openSegment (show (1/2 : ℝ) ∈ Ico (1/2) 1 by norm_num)
      (show a ∈ Ico (1/2 : ℝ) 1 from ⟨ha.le,ha₁⟩) ha.ne (Ioo_subset_openSegment ht)
    simpa only [hz,hza,min_self] using hh
  have hm₂ : StrictAntiOn F (Icc a 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (binaryPotts_continuous K).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(binaryPotts_deriv K ⟨by linarith [ht.1],ht.2⟩).deriv]
    have hh := hconc.lt_on_openSegment (show (1/2 : ℝ) ∈ Ico (1/2) 1 by norm_num)
      (show t ∈ Ico (1/2 : ℝ) 1 from ⟨(ha.trans ht.1).le,ht.2⟩)
      (ha.trans ht.1).ne (Ioo_subset_openSegment ⟨ha, ht.1⟩)
    rw [hz,hza] at hh
    by_contra! hnonneg
    simpa only [min_eq_left hnonneg, lt_irrefl] using hh
  have hright (t : ℝ) (ht : t ∈ Icc (1/2 : ℝ) 1) :
      F t ≤ F a ∧ (F t = F a ↔ t = a) := by
    rcases lt_trichotomy t a with h | rfl | h
    · have hh := hm₁ ⟨ht.1,h.le⟩ ⟨ha.le,le_rfl⟩ h
      exact ⟨hh.le, by simp [hh.ne,h.ne]⟩
    · simp
    · have hh := hm₂ ⟨le_rfl,ha₁.le⟩ ⟨h.le,ht.2⟩ h
      exact ⟨hh.le, by simp [hh.ne,h.ne']⟩
  have hsym (t : ℝ) : F (1-t) = F t := by
    simp only [F, pottsSingle_formula (by decide : 1 < (2 : ℕ))]
    rw [show 1-(1-t)=t by ring]
    norm_num
    ring
  by_cases h : 1/2 ≤ s
  · have he : s ≠ 1-a := by linarith
    simpa [F,he] using hright s ⟨h,hs.2⟩
  · have hh := hright (1-s) ⟨by linarith, by linarith [hs.1]⟩
    rw [hsym] at hh
    have hne : s ≠ a := by linarith
    have he : 1-s = a ↔ s = 1-a := by constructor <;> intro he <;> linarith
    simpa [F,hne,he] using hh

/-- Along the one-dominant simplex profiles, the two coexistence profiles are the
only maxima at the critical coupling. -/
theorem potts_coexistence_global_on_single_profiles {Q : ℕ} (hQ : 3 ≤ Q) {s : ℝ}
    (hs : s ∈ Icc (1/(Q : ℝ)) 1) :
    let F := pottsSingleFreeEnergy Q (pottsCriticalCoupling Q)
    F s ≤ F (1/Q) ∧ (F s = F (1/Q) ↔ s = 1/Q ∨ s = ((Q : ℝ)-1)/Q) := by
  let q : ℝ := Q
  let a := (q-1)/q
  let L := Real.log (q-1)
  let K := q/(q-2)*L
  let F := pottsSingleFreeEnergy Q (pottsCriticalCoupling Q)
  change F s ≤ F (1/q) ∧ (F s = F (1/q) ↔ s = 1/q ∨ s = a)
  have hq : 3 ≤ q := by
    dsimp [q]
    exact_mod_cast hQ
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q-1 := by linarith
  have hq₂ : 0 < q-2 := by linarith
  have ha : 1/2 < a := (lt_div_iff₀ hq₀).mpr (by linarith)
  have ha₁ : a < 1 := (div_lt_iff₀ hq₀).mpr (by linarith)
  have ha' : 1-a = 1/q := by dsimp [a]; field_simp
  have hza : binaryPottsSlope K a = 0 := by
    unfold binaryPottsSlope
    rw [ha']
    dsimp [a,K,L]
    rw [Real.log_div one_ne_zero hq₀.ne', Real.log_div hq₁.ne' hq₀.ne', Real.log_one]
    field_simp
    <;> ring
  have he (t : ℝ) :
      F t = pottsSingleFreeEnergy 2 K t + (Real.log 2 - Real.log q + L/2) := by
    have hlog : (1-t)*Real.log ((1-t)/(q-1)) = (1-t)*(Real.log (1-t)-L) := by
      by_cases ht : 1-t = 0
      · simp [ht]
      · rw [Real.log_div ht hq₁.ne']
    unfold F
    rw [pottsSingle_formula (by omega), pottsSingle_formula (by decide : 1 < (2 : ℕ))]
    change _ = _
    norm_num only [Nat.cast_ofNat, show (2 : ℝ)-1 = 1 by norm_num, div_one]
    change (pottsCriticalCoupling Q/2) * (t^2 + (1-t)^2/(q-1)) -
      t*Real.log t - (1-t)*Real.log ((1-t)/(q-1)) - Real.log q = _
    rw [hlog]
    change (2*(q-1)/(q-2)*L/2) * (t^2+(1-t)^2/(q-1)) -
      t*Real.log t - (1-t)*(Real.log (1-t)-L) - Real.log q = _
    dsimp [K]
    field_simp
    <;> ring
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨(by positivity : 0 ≤ 1/q).trans hs.1,hs.2⟩
  have hm := binary_two_stationary_maxima ha ha₁ hza s hs'
  have hqmax := binary_two_stationary_maxima ha ha₁ hza (1/q)
    ⟨by positivity, (div_le_iff₀ hq₀).mpr (by linarith)⟩
  have hEq := hqmax.2.mpr (Or.inr ha'.symm)
  rw [he, he, hEq, add_le_add_iff_right, add_left_inj, ← ha', or_comm]
  exact hm

theorem potts_subcritical_unique_on_single_profiles {Q : ℕ} (hQ : 3 ≤ Q) {J s : ℝ}
    (hJ : J < pottsCriticalCoupling Q) (hs : s ∈ Ioc (1/(Q : ℝ)) 1) :
    pottsSingleFreeEnergy Q J s < pottsSingleFreeEnergy Q J (1/Q) := by
  have hQ' : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h₀ : 0 < (Q : ℝ) := by linarith
  have h₁ : 0 < (Q : ℝ)-1 := by linarith
  have henergy : (1/(Q : ℝ))^2 + (1-1/(Q : ℝ))^2/((Q : ℝ)-1) <
      s^2 + (1-s)^2/((Q : ℝ)-1) := by
    have he : (s^2 + (1-s)^2/((Q : ℝ)-1)) -
        ((1/(Q : ℝ))^2 + (1-1/(Q : ℝ))^2/((Q : ℝ)-1)) =
        (Q : ℝ)/((Q : ℝ)-1)*(s-1/Q)^2 := by
      field_simp
      <;> ring
    exact sub_pos.mp (he ▸ mul_pos (div_pos h₀ h₁) (sq_pos_of_pos (sub_pos.mpr hs.1)))
  have hc := (potts_coexistence_global_on_single_profiles hQ ⟨hs.1.le,hs.2⟩).1
  simp only [pottsSingle_formula (show 1 < Q by omega)] at hc ⊢
  nlinarith only [hc, mul_pos (sub_pos.mpr hJ) (sub_pos.mpr henergy)]

theorem potts_critical_coupling_bounds {Q : ℕ} (hQ : 3 ≤ Q) :
    2 * Real.log ((Q : ℝ)-1) < pottsCriticalCoupling Q ∧
    pottsCriticalCoupling Q < (1 + 1/((Q : ℝ)-2)) * (2 * Real.log Q) := by
  have hQ' : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h₂ : 0 < (Q : ℝ)-2 := by linarith
  have h₁ : 1 < (Q : ℝ)-1 := by linarith
  have he : pottsCriticalCoupling Q = (1 + 1/((Q : ℝ)-2)) *
      (2 * Real.log ((Q : ℝ)-1)) := by
    unfold pottsCriticalCoupling
    field_simp
    <;> ring
  rw [he]
  constructor
  · exact lt_mul_of_one_lt_left (mul_pos (by norm_num) (Real.log_pos h₁))
      (lt_add_of_pos_right _ (one_div_pos.mpr h₂))
  · exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
      (Real.log_lt_log (by linarith) (by linarith : (Q : ℝ)-1 < Q)) (by norm_num)) (by positivity)

theorem potts_critical_coupling_asymptotic :
    Tendsto (fun Q : ℕ => pottsCriticalCoupling Q / (2 * Real.log Q)) atTop (𝓝 1) := by
  have hn : Tendsto (fun Q : ℕ => (Q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hn
  have hshift : Tendsto (fun Q : ℕ => (Q : ℝ)-2) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2 : ℝ) hn
  have hp : Tendsto (fun Q : ℕ => 1 + ((Q : ℝ)-2)⁻¹) atTop (𝓝 1) := by
    simpa using hshift.inv_tendsto_atTop.const_add 1
  have hq : Tendsto (fun Q : ℕ => 1 - (Q : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hn.inv_tendsto_atTop
  have hl : Tendsto (fun Q : ℕ => Real.log (1 - (Q : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp hq
  have hl' : Tendsto (fun Q : ℕ => 1 + Real.log (1 - (Q : ℝ)⁻¹) * (Real.log Q)⁻¹)
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (hl.mul hlog.inv_tendsto_atTop).const_add (1 : ℝ)
  have h := hp.mul hl'
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with Q hQ
  have hQ' : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h₀ : 0 < (Q : ℝ) := by linarith
  have h₁ : 0 < (Q : ℝ)-1 := by linarith
  have h₂ : 0 < (Q : ℝ)-2 := by linarith
  have hL : 0 < Real.log Q := Real.log_pos (by linarith)
  rw [show 1 - (Q : ℝ)⁻¹ = ((Q : ℝ)-1)/Q by field_simp, Real.log_div h₁.ne' h₀.ne']
  unfold pottsCriticalCoupling
  field_simp
  <;> ring

theorem growing_candidate_laws_threshold_dichotomy (Q : ℕ → ℕ) (γ : ℕ → ℝ) (b ε : ℝ)
    (hQ : Tendsto Q atTop atTop) (hε : 0 < ε)
    (hγ : ∀ᶠ n in atTop, (2+ε)*Real.log (Q n) ≤ γ n * β_eff b) :
    ∀ᶠ n in atTop,
      pottsSingleFreeEnergy (Q n) (γ n * β_eff b) (1/(Q n : ℝ)) <
        pottsSingleFreeEnergy (Q n) (γ n * β_eff b) (((Q n : ℝ)-1)/Q n) := by
  have h := potts_critical_coupling_asymptotic.comp hQ
  filter_upwards [(tendsto_order.mp h).2 (1+ε/2) (by linarith),
    (tendsto_atTop.mp hQ) 3, hγ] with n hn hq hg
  apply ((potts_q_ge_3_exact_first_order_threshold hq _).2.1).2
  have hq' : (3 : ℝ) ≤ Q n := by exact_mod_cast hq
  have hp : 0 < 2 * Real.log (Q n) := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hh := (div_lt_iff₀ hp).mp hn
  exact (show pottsCriticalCoupling (Q n) < (2+ε)*Real.log (Q n) by linarith).trans_le hg

/-- Subextensive pair evidence preserves any exponentially typical prior event.
The hypotheses give the prior's entropy concentration and the count of available pair checks. -/
theorem subextensive_pair_posterior_disorder
    {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    (μ : ∀ n, X n → ℝ) (D : ∀ n, Finset (X n)) (counts : ∀ n, X n → ℕ)
    (M : ℕ → ℕ) (β α : ℝ) (hβ : 0 ≤ β) (hα : 0 < α)
    (hμ : ∀ n x, 0 ≤ μ n x) (hnorm : ∀ n, ∑ x, μ n x = 1)
    (hcount : ∀ n x, counts n x ≤ M n)
    (hprior : ∀ᶠ n in atTop, ∑ x ∈ (D n)ᶜ, μ n x ≤ Real.exp (-α * n))
    (hsmall : Tendsto (fun n => (M n : ℝ)*β/n) atTop (𝓝 0)) :
    Tendsto (fun n => posteriorMass (μ n) (fun x => Real.exp ((counts n x : ℝ)*β)) (D n))
      atTop (𝓝 1) := by
  classical
  let w (n : ℕ) (x : X n) := Real.exp ((counts n x : ℝ)*β)
  have hwt (n x) : 1 ≤ w n x := Real.one_le_exp (by positivity)
  have hmax (n x) : w n x ≤ Real.exp ((M n : ℝ)*β) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount n x) hβ
  have hden (n) : 1 ≤ weightedMass (μ n) (w n) Finset.univ := by
    rw [← hnorm n]
    exact Finset.sum_le_sum fun x _ => le_mul_of_one_le_right (hμ n x) (hwt n x)
  have hcompl (n) :
      1 - posteriorMass (μ n) (w n) (D n) = posteriorMass (μ n) (w n) (D n)ᶜ := by
    have hd := (hden n).trans_lt' zero_lt_one
    let A := weightedMass (μ n) (w n) (D n)
    let B := weightedMass (μ n) (w n) (D n)ᶜ
    let Z := weightedMass (μ n) (w n) Finset.univ
    have hAB : A + B = Z := (D n).sum_add_sum_compl (fun x => μ n x * w n x)
    change 1 - A/Z = B/Z
    calc
      _ = Z/Z - A/Z := by rw [div_self hd.ne']
      _ = B/Z := by rw [← sub_div, ← hAB, add_sub_cancel_left]
  have hbound : ∀ᶠ n in atTop,
      posteriorMass (μ n) (w n) (D n)ᶜ ≤ Real.exp (-(α/2) * n) := by
    filter_upwards [hprior, (tendsto_order.mp hsmall).2 (α/2) (by positivity),
      eventually_gt_atTop (0 : ℕ)] with n hp hs hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs' := (div_lt_iff₀ hn').mp hs
    have hsum : weightedMass (μ n) (w n) (D n)ᶜ ≤ Real.exp ((M n : ℝ)*β) * Real.exp (-α*n) := by
      unfold weightedMass
      calc
        _ ≤ ∑ x ∈ (D n)ᶜ, μ n x * Real.exp ((M n : ℝ)*β) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmax n x) (hμ n x)
        _ ≤ _ := by
          rw [← Finset.sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
    apply (div_le_iff₀ ((hden n).trans_lt' zero_lt_one)).mpr
    refine hsum.trans ?_
    rw [← Real.exp_add]
    calc
      _ ≤ Real.exp (-(α/2)*n) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le (hden n)
  have he : Tendsto (fun n : ℕ => Real.exp (-(α/2)*(n : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_natCast_atTop_atTop (R := ℝ)
    exact Real.tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg (show -(α/2) < 0 by linarith))
  have hzero : Tendsto (fun n => posteriorMass (μ n) (w n) (D n)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun n => div_nonneg
        (Finset.sum_nonneg fun x _ => mul_nonneg (hμ n x) (Real.exp_pos _).le)
        ((hden n).trans' zero_le_one)) hbound
  have hh := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hzero
  apply (show Tendsto (fun n => 1 - posteriorMass (μ n) (w n) (D n)ᶜ) atTop (𝓝 1) by
    simpa only [sub_zero] using hh).congr
  intro n
  rw [← hcompl, sub_sub_cancel]

end

end TongWorld
