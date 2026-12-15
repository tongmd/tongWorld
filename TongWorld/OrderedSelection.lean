import TongWorld.OrderedConcentration
import TongWorld.OrderedTheta
import TongWorld.CutoffTail

/-! # Selection of a harmonic in the ordered phase -/

noncomputable section
namespace TongWorld
open Filter Topology
open private besselRatio_pos from TongWorld.ConfigurationSpaceCrystallization

def orderedField (γ : ℝ) := Classical.choose
  (circlePressure_saddle (γ := γ) (b := 1) zero_le_one)

def orderedAmplitude (γ : ℝ) := besselRatio (orderedField γ)

theorem ordered_phase_spec {γ : ℝ} (hγ : 1 < γ) :
    0 < orderedAmplitude γ ∧ circlePressure γ 1 = circlePhiAtt γ 1 (orderedAmplitude γ) ∧
    CircleExponentialConcentration γ (orderedAmplitude γ) := by
  obtain ⟨hh,hs,h0,hp⟩ := Classical.choose_spec
    (circlePressure_saddle (γ := γ) (b := 1) zero_le_one)
  have hpos := zero_lt_one.trans hγ
  change orderedField γ = 2 * (γ * 1 / (1 + 1 * besselRatio (orderedField γ)^2)) *
    besselRatio (orderedField γ) at hs
  change orderedField γ = 0 → γ * 1 ≤ 1 at h0
  simp only [mul_one,one_mul] at hs h0
  exact ⟨besselRatio_pos (hh.lt_of_ne (fun e => (not_le.mpr hγ) (h0 e.symm))),hp,
    circle_exponential_concentration hpos hh hs h0⟩

def oddsRate (γ : ℝ) := γ * orderedAmplitude γ ^ 2 / (1 + orderedAmplitude γ ^ 2)

def thetaOdds (γ c : ℝ) :=
  ∑' k : ℕ, Real.exp (-(c * oddsRate γ) * (((k:ℝ)+2)^2 - 1))

theorem thetaOdds_summable {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (-(c * oddsRate γ) * (((k:ℝ)+2)^2 - 1))) := by
  apply circle_theta_summable
  have h := (ordered_phase_spec hγ).1
  have hg := zero_lt_one.trans hγ
  unfold oddsRate
  positivity

variable {γ c : ℝ} (hγ : 1 < γ) (σ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝 0))
include hγ hσ

theorem ordered_noise_regimes {j : ℕ} (hj : 1 < j) :
    let L := fun n : ℕ => Real.log
      (circlePartition n ⌊γ*n⌋₊ (attenuation 1 (σ n)) /
        circlePartition n ⌊γ*n⌋₊ (attenuation j (σ n)))
    let a := fun n : ℕ => (n:ℝ) * σ n ^ 2
    (Tendsto a atTop (𝓝 0) → Tendsto L atTop (𝓝 0)) ∧
    (∀ c, Tendsto a atTop (𝓝 c) →
      Tendsto L atTop (𝓝 (c * ((j:ℝ)^2-1) * oddsRate γ))) ∧
    (Tendsto a atTop atTop → Tendsto L atTop atTop) := by
  obtain ⟨hm,_,hc⟩ := ordered_phase_spec hγ
  obtain ⟨h₁,h₂,h₃⟩ := continuous_joint_noise_size_three_regimes
    (zero_lt_one.trans hγ) hm hj σ hσ hc
  refine ⟨h₁,fun c h => ?_,h₃⟩
  simpa only [oddsRate, mul_div_assoc, mul_assoc] using h₂ c h

theorem ordered_low_modes (J : ℕ → ℕ) (hJ : Tendsto J atTop atTop) (hc : 0 < c)
    (hs : Tendsto (fun n : ℕ => (n:ℝ) * σ n ^ 2) atTop (𝓝 c)) :
    Tendsto (fun n => circlePosteriorOdds n ⌊γ*n⌋₊ (min (J n) n) (σ n))
      atTop (𝓝 (thetaOdds γ c)) := by
  obtain ⟨hm,_,hconc⟩ := ordered_phase_spec hγ
  have hK : Tendsto (fun n => min (J n) n) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hJ.eventually (eventually_ge_atTop k), eventually_ge_atTop k]
      with n hj hn using le_min hj hn
  simpa only [thetaOdds, oddsRate, neg_mul] using
    uv_cutoff_critical_window_theta_bound (fun n => min (J n) n) σ
      (zero_lt_one.trans hγ) hm hc hconc hσ hs hK (cutoff_truncation_log J hJ)

theorem ordered_low_modes_infinite (J : ℕ → ℕ) (hJ : Tendsto J atTop atTop)
    (hs : Tendsto (fun n : ℕ => (n:ℝ) * σ n ^ 2) atTop atTop) :
    Tendsto (fun n => circlePosteriorOdds n ⌊γ*n⌋₊ (min (J n) n) (σ n))
      atTop (𝓝 0) := by
  obtain ⟨hm,_,hconc⟩ := ordered_phase_spec hγ
  exact uv_cutoff_large_noise_subexponential (fun n => min (J n) n) σ
    (zero_lt_one.trans hγ) hm hconc hσ hs (cutoff_truncation_log J hJ)

end TongWorld
end
