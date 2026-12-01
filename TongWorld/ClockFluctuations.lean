import Mathlib

/-! # Exact finite fluctuations of independent attenuation clocks -/
namespace TongWorld
open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def attenuationClockReading {Ω : Type*}
    (r : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  -Real.log (∏ i ∈ Finset.range n, r i ω)/m

/-- For actual products of independent positive attenuation factors with
square-integrable logarithms of common mean m and variance σ², calibration
has exact mean n, variance nσ²/m², and fractional RMS σ/(m√n). Pairwise
independence suffices; the factor laws need not be identical. -/
theorem independent_clock_fluctuations {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ → Ω → ℝ)
    (hr : ∀ i ω, 0 < r i ω)
    (hL2 : ∀ i, MemLp (fun ω => -Real.log (r i ω)) 2 μ)
    (hInd : Pairwise (fun i j => IndepFun (fun ω => -Real.log (r i ω))
      (fun ω => -Real.log (r j ω)) μ))
    (m σ : ℝ) (hm : 0 < m) (hσ : 0 ≤ σ)
    (hmean : ∀ i, (∫ ω, -Real.log (r i ω) ∂μ) = m)
    (hvar : ∀ i, variance (fun ω => -Real.log (r i ω)) μ = σ^2)
    (n : ℕ) (hn : 0 < n) :
    (∫ ω, attenuationClockReading r m n ω ∂μ) = n ∧
    variance (attenuationClockReading r m n) μ = (n : ℝ)*σ^2/m^2 ∧
    Real.sqrt (variance (attenuationClockReading r m n) μ)/(n : ℝ) =
      σ/(m*Real.sqrt (n : ℝ)) := by
  let L : ℕ → Ω → ℝ := fun i ω => -Real.log (r i ω)
  have he : attenuationClockReading r m n = fun ω => m⁻¹*(∑ i ∈ Finset.range n, L i ω) := by
    funext ω
    dsimp [attenuationClockReading,L]
    rw [Real.log_prod (Finset.range n) (fun i => r i ω) (fun i _ => (hr i ω).ne')]
    rw [Finset.sum_neg_distrib]
    ring
  have hμ : (∫ ω, attenuationClockReading r m n ω ∂μ) = n := by
    rw [he,integral_const_mul,integral_finset_sum _ (fun i _ => (hL2 i).integrable (by norm_num))]
    simp only [L,hmean,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp [hm.ne']
  have hV : variance (attenuationClockReading r m n) μ = (n : ℝ)*σ^2/m^2 := by
    rw [he,variance_mul]
    have hs := IndepFun.variance_sum (s := Finset.range n) (X := L)
      (fun i _ => hL2 i) (fun i _ j _ hij => hInd hij)
    have hsum : (fun ω => ∑ i ∈ Finset.range n, L i ω) =
        ∑ i ∈ Finset.range n, L i := by ext ω; simp
    rw [hsum,hs]
    simp only [L,hvar,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  refine ⟨hμ,hV,?_⟩
  rw [hV,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_sq hσ,Real.sqrt_sq hm.le]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsqrt := Real.sq_sqrt hnR.le
  have hspos := Real.sqrt_pos.mpr hnR
  field_simp [hm.ne',hnR.ne',hspos.ne']
  calc
    _ = σ*m*(Real.sqrt (n : ℝ))^2 := by ring
    _ = _ := by rw [hsqrt]; ring

end TongWorld
