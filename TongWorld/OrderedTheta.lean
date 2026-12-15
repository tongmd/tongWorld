import TongWorld.ContinuousLawSelectionLimits

/-!
# Harmonic odds beyond the critical noise window

When nσ² tends to infinity the contribution of the nearest harmonics
is bounded by a fixed summable theta series times a vanishing exponential.
The remaining error is exponentially small in n per candidate.
-/

namespace TongWorld
open Filter Set
open scoped Topology

open private attenuation_pos attenuation_le_one attenuation_antitone attenuation_distance
  circle_odds_nonneg circle_odds_split_bound attenuation_gap_lower cutoff_exp_error_tendsto
  from TongWorld.ContinuousLawSelectionLimits

private theorem theta_split_exp {A d s n : ℝ} (hA : 0 < A) (hd : 2 ≤ d) (hs : 2 ≤ n*s) :
    Real.exp (-(A*n*min (d*s) 1)) ≤
      Real.exp (-A*(n*s)) * Real.exp (-A*d) + Real.exp (-A*n) := by
  rcases le_total (d*s) 1 with h | h
  · rw [min_eq_left h, ← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hsum : n*s+d ≤ n*s*d := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hd), hs, hd]
    linarith only [mul_le_mul_of_nonneg_left hsum hA.le]
  · rw [min_eq_right h, mul_one, ← neg_mul A n]
    exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

private theorem theta_odds_majorant (σ : ℕ → ℝ) {γ m : ℝ} (hγ : 0 < γ)
    (hm : 0 < m) (hconc : CircleExponentialConcentration γ m)
    (hσ : Tendsto σ atTop (𝓝 0)) (hs : Tendsto (fun n : ℕ => (n : ℝ)*σ n^2) atTop atTop) :
    ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      circlePartition n ⌊γ * n⌋₊ (attenuation (k+2) (σ n)) /
          circlePartition n ⌊γ * n⌋₊ (attenuation 1 (σ n)) ≤
      Real.exp (-A*((n:ℝ)*σ n^2)) * Real.exp (-A*(((k:ℝ)+2)^2-1)) +
        (Real.exp (-A*n) + Real.exp (-r*n)) := by
  let A := (m^2/4)*(γ/2)*(1/4)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨r, hr, hconc'⟩ := hconc (m^2/2) (by positivity)
  refine ⟨A,r/2,hA,by positivity,?_⟩
  have hsmall : Tendsto (fun n => σ n ^ 2) atTop (𝓝 0) := by simpa using hσ.pow 2
  have hN := (tendsto_atTop.mp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)) 2
  filter_upwards [hN, hconc', hs.eventually_ge_atTop 2,
    (tendsto_order.mp hsmall).2 (min (1/2) (r/(4*γ))) (by positivity)] with n hn hcn hsn hsm k
  let N := ⌊γ * (n:ℝ)⌋₊
  have hNn : γ/2 * (n:ℝ) ≤ N := by
    unfold N
    linarith only [Nat.lt_floor_add_one (γ * (n:ℝ)), hn]
  let a := attenuation (k+2) (σ n)
  let b := attenuation 1 (σ n)
  let d := ((k:ℝ)+2)^2-1
  have hd : 2 ≤ d := by unfold d; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hab : a ≤ b := attenuation_antitone _ (by omega)
  have hb := attenuation_le_one 1 (σ n)
  have ha := (attenuation_pos (k+2) (σ n)).le
  have hbn := (attenuation_pos 1 (σ n)).le
  have hbnd : |b-1| ≤ σ n ^ 2 := by
    simpa [b] using attenuation_distance (b := b) (j := 1) (σ := σ n) ⟨le_rfl, hb⟩
  have hfloor : (N:ℝ) ≤ γ * n := Nat.floor_le (by positivity)
  have hp := continuous_tilted_density_ratio_bound n N hbn
    {θ | m^2/2 ≤ |orderParamSq θ - m^2|}
  have hp' : circleTiltedProb n N b {θ | m^2/2 ≤ |orderParamSq θ - m^2|} ≤
      Real.exp (-(r/2)*n) := by
    refine (hp.trans (mul_le_mul_of_nonneg_left hcn (Real.exp_pos _).le)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hM : 2 * (N:ℝ) * |b-1| ≤ 2 * (γ*n) * (r/(4*γ)) := by
      gcongr
      exact hbnd.trans (hsm.le.trans (min_le_right _ _))
    have he : 2 * (γ*(n:ℝ)) * (r/(4*γ)) = r/2*n := by field_simp; ring
    linarith only [hM, he]
  have hgap : min (d*σ n^2) 1 / 4 ≤ b-a := by
    simpa [a,b,d, Nat.cast_add] using attenuation_gap_lower (j := k+2)
      (by omega) (hsm.le.trans (min_le_left _ _))
  have hd0 : 0 ≤ d := by linarith
  have hprod : A*n*min (d*σ n^2) 1 ≤ m^2/4 * (N:ℝ) * (b-a) := by
    calc
      _ = m^2/4 * (γ/2 * (n:ℝ)) * (min (d*σ n^2) 1 / 4) := by unfold A; ring
      _ ≤ _ := by gcongr
  have hE := (Real.exp_le_exp.mpr
    (show -(m^2/4)*(N:ℝ)*(b-a) ≤ -(A*n*min (d*σ n^2) 1) by linarith only [hprod])).trans
      (theta_split_exp hA hd hsn)
  have hw := circle_odds_split_bound n N ha hab hb hm
  exact hw.trans ((add_le_add hE hp').trans_eq (add_assoc _ _ _))

/-- A subexponential number of candidates suffices, even for bounded cutoffs. -/
theorem uv_cutoff_large_noise_subexponential (J : ℕ → ℕ) (σ : ℕ → ℝ) {γ m : ℝ}
    (hγ : 0 < γ) (hm : 0 < m)
    (hconc : CircleExponentialConcentration γ m) (hσ : Tendsto σ atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * σ n ^ 2) atTop atTop)
    (hlogJ : Tendsto (fun n : ℕ => Real.log (J n) / n) atTop (𝓝 0)) :
    Tendsto (fun n => circlePosteriorOdds n ⌊γ * n⌋₊ (J n) (σ n)) atTop (𝓝 0) := by
  obtain ⟨A,r,hA,hr,hbound⟩ := theta_odds_majorant σ hγ hm hconc hσ hs
  let major (k : ℕ) := Real.exp (-A * (((k:ℝ)+2)^2-1))
  let q (n : ℕ) := Real.exp (-A * ((n:ℝ) * σ n^2))
  let err (n : ℕ) := Real.exp (-A*n) + Real.exp (-r*n)
  have hmj : Summable major := circle_theta_summable hA
  have hq : Tendsto q atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_neg_of_pos hA))
  have herr : Tendsto (fun n => (J n:ℝ) * err n) atTop (𝓝 0) := by
    simpa [err, mul_add] using (cutoff_exp_error_tendsto J hlogJ hA).add
      (cutoff_exp_error_tendsto J hlogJ hr)
  have hu : Tendsto (fun n => q n * (∑' k, major k) + (J n:ℝ) * err n) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_add] using (hq.mul_const (∑' k, major k)).add herr
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hu
  · exact Finset.sum_nonneg fun _ _ => circle_odds_nonneg _ _ _ _
  filter_upwards [hbound] with n hn
  refine (Finset.sum_le_sum (s := Finset.range (J n-1)) (fun k _ => hn k)).trans ?_
  change (∑ k ∈ Finset.range (J n-1), (q n * major k + err n)) ≤ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hmj.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le))
      (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (J n) 1) (by unfold err; positivity))

theorem uv_cutoff_large_noise_theta_zero (J : ℕ → ℕ) (σ : ℕ → ℝ) {γ m : ℝ}
    (hγ : 0 < γ) (hm : 0 < m)
    (hconc : CircleExponentialConcentration γ m) (hσ : Tendsto σ atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * σ n ^ 2) atTop atTop)
    (_hJ : Tendsto J atTop atTop)
    (hlogJ : Tendsto (fun n : ℕ => Real.log (J n) / n) atTop (𝓝 0)) :
    Tendsto (fun n => circlePosteriorOdds n ⌊γ * n⌋₊ (J n) (σ n)) atTop (𝓝 0) :=
  uv_cutoff_large_noise_subexponential J σ hγ hm hconc hσ hs hlogJ

end TongWorld
