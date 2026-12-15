import TongWorld.CenteredCutoff
import TongWorld.CutoffPosterior

/-! # Sharp first-mode posterior for a growing uniform prior -/

namespace TongWorld
open Filter Topology

theorem sharp_harmonic_cutoff {γ : ℝ} (hγ : 1 < γ) (σ : ℕ → ℝ)
    (hσ : Tendsto σ atTop (𝓝 0)) (J : ℕ → ℕ) (hJ : Tendsto J atTop atTop) :
    let a := fun n : ℕ => (n:ℝ)*σ n^2
    let r := fun n => (J n:ℝ) / firstEvidence γ σ n
    let p := fun n => circleFirstPosterior n ⌊γ*n⌋₊ (J n) (σ n)
    let limit := fun θ : ℝ =>
      (∀ ρ : ℝ, Tendsto r atTop (𝓝 ρ) → Tendsto p atTop (𝓝 (1 + θ + ρ)⁻¹)) ∧
      (Tendsto r atTop atTop → Tendsto p atTop (𝓝 0))
    (Tendsto a atTop (𝓝 0) → Tendsto p atTop (𝓝 0)) ∧
    (∀ c : ℝ, 0 < c → Tendsto a atTop (𝓝 c) → limit (thetaOdds γ c)) ∧
    (Tendsto a atTop atTop → limit 0 ∧
      (Tendsto p atTop (𝓝 1) ↔ Tendsto r atTop (𝓝 0))) := by
  refine ⟨fun h => uv_cutoff_subcritical_noise_vanishes J σ (zero_lt_one.trans hγ).le h hJ,?_,?_⟩
  · intro c hc hs
    have ht := centered_cutoff_finite hγ σ hσ J hJ hc hs
    exact ⟨fun _ hr => cutoff_posterior_finite ht hr, cutoff_posterior_infinite ht⟩
  · intro hs
    have ht := centered_cutoff_infinite hγ σ hσ J hJ hs
    exact ⟨⟨fun _ hr => cutoff_posterior_finite ht hr,cutoff_posterior_infinite ht⟩,
      cutoff_posterior_one_iff ht⟩

end TongWorld
