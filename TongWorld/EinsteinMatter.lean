import TongWorld.EinsteinHilbertTests

/-! # The sourced Einstein equation from the total action

The symmetric stress tensor is specified by the actual directional derivative
of the matter action. With δS_m = -(1/(2c)) ∫√|g| T_ij δg^ij and the
Einstein–Hilbert prefactor c³/(16πG), stationarity gives 8πG/c⁴. -/
set_option maxHeartbeats 1000000
namespace TongWorld
open MeasureTheory
open scoped BigOperators Matrix

theorem einstein_with_matter_of_stationary {n : ℕ}
    (a b : Fin (n+1) → ℝ) (hab : a ≤ b)
    (q : (Fin (n+1) → ℝ) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (sign Λ c G : ℝ) (hc : c ≠ 0) (hG : G ≠ 0)
    (hq : ∀ i j, ContDiff ℝ 3 (fun x => q x i j))
    (hpos : ∀ x, 0 < sign / (q x).det) (hqsym : ∀ x i j, q x i j = q x j i)
    (matterAction : ((Fin (n+1) → ℝ) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ) → ℝ)
    (T : Fin (n+1) → Fin (n+1) → (Fin (n+1) → ℝ) → ℝ)
    (hT : ∀ i j, Continuous (T i j)) (hTsym : ∀ i j x, T i j x = T j i x)
    (hMatter : ∀ h : (Fin (n+1) → ℝ) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
      (∀ i j, ContDiff ℝ 3 (fun x => h x i j)) → HasCompactSupport h →
      tsupport h ⊆ openBox a b → (∀ x i j, h x i j = h x j i) →
      ∀ δ : ℝ, 0 < δ → (∀ ε x, 0 < sign / (saturatedMetric q h δ ε x).det) →
      HasDerivAt (fun ε => matterAction (saturatedMetric q h δ ε))
        (-(1/(2*c)) * (∫ x in Set.Icc a b, metricVolume (fun y => (q y)⁻¹) sign x *
          ∑ i, ∑ j, h x i j * T i j x)) 0)
    (hstat : ∀ h : (Fin (n+1) → ℝ) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
      (∀ i j, ContDiff ℝ 3 (fun x => h x i j)) → HasCompactSupport h →
      tsupport h ⊆ openBox a b → (∀ x i j, h x i j = h x j i) →
      ∀ δ : ℝ, 0 < δ → (∀ ε x, 0 < sign / (saturatedMetric q h δ ε x).det) →
      HasDerivAt (fun ε => (c^3/(16*Real.pi*G)) *
        einsteinHilbertAction a b (saturatedMetric q h δ ε) sign Λ +
          matterAction (saturatedMetric q h δ ε)) 0 0) :
    ∀ i j x, x ∈ openBox a b → einsteinTensor q Λ i j x = (8*Real.pi*G/c^4) * T i j x := by
  let A := c^3/(16*Real.pi*G)
  let B := 1/(2*c)
  let V := metricVolume (fun y => (q y)⁻¹) sign
  have hdet (x) : (q x).det ≠ 0 := by
    intro hz
    have hp := hpos x
    rw [hz,div_zero] at hp
    exact lt_irrefl 0 hp
  have hg := matrix_inv_field_contDiff 1 q (fun i j => (hq i j).of_le (by norm_num)) hdet
  have hgpos (x) : 0 < sign * ((q x)⁻¹).det := by
    simpa only [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,← div_eq_mul_inv] using hpos x
  have hv : Continuous V := (metric_volume_contDiff _ sign hg hgpos).continuous
  have hEc := einsteinTensor_continuous q Λ hq hdet
  have hEs := einsteinTensor_symmetric q sign Λ hq hpos hqsym
  have hz : ∀ i j x, x ∈ openBox a b →
      V x * (A * einsteinTensor q Λ i j x - B * T i j x) = 0 := by
    apply symmetric_tensor_box_fundamental_lemma a b
      (fun i j x => V x * (A * einsteinTensor q Λ i j x - B * T i j x))
      (fun i j => hv.mul ((continuous_const.mul (hEc i j)).sub
        (continuous_const.mul (hT i j))))
      (fun i j x => by dsimp only; rw [hEs i j x,hTsym i j x])
    intro h hh hcompact hsupport hsym
    obtain ⟨δ,hδ,hcurve,hd⟩ := einsteinHilbertAction_compact_variation a b hab q h sign Λ
      hq hh hcompact hsupport hpos hqsym hsym
    have hdm := hMatter h hh hcompact hsupport hsym δ hδ hcurve
    have he := ((hd.const_mul A).add hdm).unique (hstat h hh hcompact hsupport hsym δ hδ hcurve)
    let FE := fun x => V x * ∑ i, ∑ j, h x i j * einsteinTensor q Λ i j x
    let FT := fun x => V x * ∑ i, ∑ j, h x i j * T i j x
    have hFE : Continuous FE := by
      apply hv.mul
      apply continuous_finset_sum
      intro i _
      apply continuous_finset_sum
      intro j _
      exact (hh i j).continuous.mul (hEc i j)
    have hFT : Continuous FT := by
      apply hv.mul
      apply continuous_finset_sum
      intro i _
      apply continuous_finset_sum
      intro j _
      exact (hh i j).continuous.mul (hT i j)
    have hEq (x) : (∑ i, ∑ j, h x i j *
        (V x * (A * einsteinTensor q Λ i j x - B * T i j x))) = A*FE x-B*FT x := by
      simp only [FE,FT,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
        apply Finset.sum_congr rfl <;> intro j _ <;> ring
    simp_rw [hEq]
    rw [integral_sub (continuous_const.mul hFE).integrableOn_Icc (continuous_const.mul hFT).integrableOn_Icc,
      integral_const_mul,integral_const_mul]
    change A * (∫ x in Set.Icc a b, FE x) + -B * (∫ x in Set.Icc a b, FT x) = 0 at he
    linarith
  intro i j x hx
  have he := (mul_eq_zero.mp (hz i j x hx)).resolve_left (Real.sqrt_pos.mpr (hgpos x)).ne'
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  dsimp [A,B] at he
  field_simp (discharger := simp_all) [hc,hG,hπ] at he ⊢
  nlinarith

end TongWorld
