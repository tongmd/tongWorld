import TongWorld.EinsteinHilbertVariation
import TongWorld.MetricGerms
import TongWorld.RicciSymmetry
import TongWorld.SymmetricTensorTests

/-! # Compact metric tests and the Einstein tensor -/
set_option maxHeartbeats 1000000
namespace TongWorld
open MeasureTheory
open scoped BigOperators Matrix ContDiff

noncomputable def einsteinTensor {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (Λ : ℝ)
    (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  connectionRicci (leviCivitaConnection (fun y => (q y)⁻¹)) i j x -
    (1/2 : ℝ) * ((q x)⁻¹) i j * (metricScalarCurvature q x - 2*Λ)

theorem symmetric_trace_contraction {I : Type*} [Fintype I] [DecidableEq I]
    (g H : Matrix I I ℝ) (hsym : ∀ i j, g i j = g j i) :
    Matrix.trace (g*H) = ∑ i, ∑ j, H i j * g i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hsym j i]
  ring

theorem einstein_contraction_identity {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (Λ : ℝ)
    (hsym : ∀ x i j, q x i j = q x j i) (H : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ((∑ i, ∑ j, H i j * connectionRicci
        (leviCivitaConnection (fun y => (q y)⁻¹)) i j x) -
      (1/2 : ℝ) * Matrix.trace ((q x)⁻¹ * H) * (metricScalarCurvature q x - 2*Λ)) =
      ∑ i, ∑ j, H i j * einsteinTensor q Λ i j x := by
  rw [symmetric_trace_contraction _ _ (inverse_metric_symmetric q hsym x)]
  simp only [einsteinTensor, mul_sub, Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul]
  congr 1
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

theorem saturatedMetric_parameterD {n : ℕ}
    (q h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (hδ : δ ≠ 0)
    (x : Fin n → ℝ) : metricParameterD (saturatedMetric q h δ) 0 x = h x := by
  ext i j
  have hd := (hasDerivAt_const (0 : ℝ) (q x i j)).add
    ((saturatedParameter_hasDerivAt δ hδ).mul_const (h x i j))
  simpa only [metricParameterD, parameterD, saturatedMetric, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, zero_add, one_mul] using hd.deriv

/-- Every smooth compact symmetric test tensor has a nondegenerate metric
curve whose actual action derivative is its Einstein-tensor pairing. -/
theorem einsteinHilbertAction_compact_variation {n : ℕ}
    (a b : Fin (n+1) → ℝ) (hab : a ≤ b)
    (q h : (Fin (n+1) → ℝ) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (sign Λ : ℝ)
    (hq : ∀ i j, ContDiff ℝ 3 (fun x => q x i j))
    (hh : ∀ i j, ContDiff ℝ 3 (fun x => h x i j))
    (hcompact : HasCompactSupport h) (hsupport : tsupport h ⊆ openBox a b)
    (hpos : ∀ x, 0 < sign / (q x).det)
    (hqsym : ∀ x i j, q x i j = q x j i) (hhsym : ∀ x i j, h x i j = h x j i) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ ε x, 0 < sign / (saturatedMetric q h δ ε x).det) ∧
      HasDerivAt (fun ε => einsteinHilbertAction a b (saturatedMetric q h δ ε) sign Λ)
        (∫ x in Set.Icc a b, metricVolume (fun y => (q y)⁻¹) sign x *
          ∑ i, ∑ j, h x i j * einsteinTensor q Λ i j x) 0 := by
  have hqcont : Continuous q := continuous_pi (fun i => continuous_pi (fun j => (hq i j).continuous))
  have hhcont : Continuous h := continuous_pi (fun i => continuous_pi (fun j => (hh i j).continuous))
  have hmul (x) : 0 < sign * (q x).det := by
    simpa only [div_pos_iff,mul_pos_iff] using hpos x
  obtain ⟨δ,hδ,hcurve,hbase,htangent⟩ := compact_metric_admissible_curve q h sign
    hqcont hhcont hcompact hmul
  have hcurvepos (ε x) : 0 < sign / (saturatedMetric q h δ ε x).det := by
    simpa only [div_pos_iff,mul_pos_iff] using hcurve ε x
  have hdet (ε x) : (saturatedMetric q h δ ε x).det ≠ 0 := by
    intro hz
    have hp := hcurve ε x
    rw [hz,mul_zero] at hp
    exact lt_irrefl 0 hp
  have hsym (ε x i j) : saturatedMetric q h δ ε x i j = saturatedMetric q h δ ε x j i := by
    simp only [saturatedMetric,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hqsym x i j,hhsym x i j]
  have hb (i j k l) (x) (hx : x l = a l ∨ x l = b l) :
      connectionParameterD (fun ε => leviCivitaConnection
        (fun y => (saturatedMetric q h δ ε y)⁻¹)) 0 i j k x = 0 := by
    apply saturated_connectionParameterD_zero q h δ x _ 0 i j k
    intro hxs
    have hi := hsupport hxs l (Set.mem_univ l)
    rcases hx with hx | hx
    · exact (ne_of_gt hi.1) hx
    · exact (ne_of_lt hi.2) hx
  have hd := einsteinHilbertAction_family_hasDerivAt a b hab (saturatedMetric q h δ) sign Λ
    (saturatedMetric_contDiff q h δ 3 hq hh) hdet hcurvepos hsym hb
  have hbasefn : saturatedMetric q h δ 0 = q := funext hbase
  simp only [hbasefn, saturatedMetric_parameterD q h δ hδ.ne', saturatedMetric,
    saturatedParameter_zero,zero_smul,add_zero] at hd
  refine ⟨δ,hδ,hcurvepos,?_⟩
  convert hd using 1
  apply integral_congr_ae
  filter_upwards [] with x
  exact congrArg (fun z => metricVolume (fun y => (q y)⁻¹) sign x * z)
    (einstein_contraction_identity q Λ hqsym (h x) x).symm

theorem einsteinTensor_continuous {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (Λ : ℝ)
    (hq : ∀ i j, ContDiff ℝ 3 (fun x => q x i j)) (hdet : ∀ x, (q x).det ≠ 0)
    (i j : Fin n) : Continuous (einsteinTensor q Λ i j) := by
  have hslice : Continuous (fun x : Fin n → ℝ => ((0 : ℝ),x)) :=
    continuous_const.prodMk continuous_id
  have hg := matrix_inv_field_contDiff 3 q hq hdet
  have hgdet (x : Fin n → ℝ) : ((q x)⁻¹).det ≠ 0 := by
    simpa only [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,ne_eq,inv_eq_zero] using hdet x
  have hΓ (a b c : Fin n) := joint_leviCivita_contDiff (r := 2)
    (fun _ : ℝ => fun x => (q x)⁻¹)
    (fun i j => (hg i j).comp contDiff_snd) (fun _ => hgdet) a b c
  have hR (a b : Fin n) : Continuous
      (connectionRicci (leviCivitaConnection (fun x => (q x)⁻¹)) a b) := by
    simpa only [Function.comp_def] using
      (joint_connectionRicci_contDiff (fun _ : ℝ => leviCivitaConnection (fun x => (q x)⁻¹))
        hΓ a b).continuous.comp hslice
  have hscalar : Continuous (metricScalarCurvature q) := by
    apply continuous_finset_sum
    intro a _
    apply continuous_finset_sum
    intro b _
    exact (hq a b).continuous.mul (hR a b)
  exact (hR i j).sub ((continuous_const.mul (hg i j).continuous).mul
    (hscalar.sub continuous_const))

theorem einsteinTensor_symmetric {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (sign Λ : ℝ)
    (hq : ∀ i j, ContDiff ℝ 3 (fun x => q x i j))
    (hpos : ∀ x, 0 < sign / (q x).det) (hsym : ∀ x i j, q x i j = q x j i)
    (i j : Fin n) (x : Fin n → ℝ) : einsteinTensor q Λ i j x = einsteinTensor q Λ j i x := by
  have hdet (y) : (q y).det ≠ 0 := by
    intro hz
    have hp := hpos y
    rw [hz,div_zero] at hp
    exact lt_irrefl 0 hp
  have hg := matrix_inv_field_contDiff 2 q (fun a b => (hq a b).of_le (show (2 : WithTop ℕ∞) ≤ 3 by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))) hdet
  have hgpos (y) : 0 < sign * ((q y)⁻¹).det := by
    simpa only [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,← div_eq_mul_inv] using hpos y
  unfold einsteinTensor
  rw [metricRicci_symmetric (fun y => (q y)⁻¹) sign hg hgpos
    (inverse_metric_symmetric q hsym) i j x, inverse_metric_symmetric q hsym x i j]

/-- Stationarity of the actual Einstein–Hilbert action for the constructed
compact symmetric metric curves implies the pointwise vacuum Einstein
equation with cosmological constant in the box interior. -/
theorem einstein_of_stationary {n : ℕ}
    (a b : Fin (n+1) → ℝ) (hab : a ≤ b)
    (q : (Fin (n+1) → ℝ) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (sign Λ : ℝ)
    (hq : ∀ i j, ContDiff ℝ 3 (fun x => q x i j))
    (hpos : ∀ x, 0 < sign / (q x).det) (hqsym : ∀ x i j, q x i j = q x j i)
    (hstat : ∀ h : (Fin (n+1) → ℝ) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
      (∀ i j, ContDiff ℝ 3 (fun x => h x i j)) → HasCompactSupport h →
      tsupport h ⊆ openBox a b → (∀ x i j, h x i j = h x j i) →
      ∀ δ : ℝ, 0 < δ → (∀ ε x, 0 < sign / (saturatedMetric q h δ ε x).det) →
      HasDerivAt (fun ε => einsteinHilbertAction a b (saturatedMetric q h δ ε) sign Λ) 0 0) :
    ∀ i j x, x ∈ openBox a b → einsteinTensor q Λ i j x = 0 := by
  have hdet (x) : (q x).det ≠ 0 := by
    intro hz
    have hp := hpos x
    rw [hz,div_zero] at hp
    exact lt_irrefl 0 hp
  have hg := matrix_inv_field_contDiff 1 q (fun i j => (hq i j).of_le (by norm_num)) hdet
  have hgpos (x) : 0 < sign * ((q x)⁻¹).det := by
    simpa only [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,← div_eq_mul_inv] using hpos x
  let V := metricVolume (fun y => (q y)⁻¹) sign
  have hv : Continuous V := (metric_volume_contDiff _ sign hg hgpos).continuous
  have hpair := symmetric_tensor_box_fundamental_lemma a b
    (fun i j x => V x * einsteinTensor q Λ i j x)
    (fun i j => hv.mul (einsteinTensor_continuous q Λ hq hdet i j))
    (fun i j x => congrArg (fun z => V x * z)
      (einsteinTensor_symmetric q sign Λ hq hpos hqsym i j x))
  have hz : ∀ i j x, x ∈ openBox a b → V x * einsteinTensor q Λ i j x = 0 := by
    apply hpair
    intro h hh hc hs hsym
    obtain ⟨δ,hδ,hcurve,hd⟩ := einsteinHilbertAction_compact_variation a b hab q h sign Λ
      hq hh hc hs hpos hqsym hsym
    have he := hd.unique (hstat h hh hc hs hsym δ hδ hcurve)
    convert he using 1
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  intro i j x hx
  exact (mul_eq_zero.mp (hz i j x hx)).resolve_left (Real.sqrt_pos.mpr (hgpos x)).ne'

end TongWorld
