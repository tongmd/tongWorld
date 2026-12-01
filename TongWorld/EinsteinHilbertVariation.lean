import TongWorld.MetricFamilies
import TongWorld.BoxParameterIntegral

/-! # Einstein–Hilbert first variation of nonlinear metric families -/
set_option maxHeartbeats 1000000
namespace TongWorld
open MeasureTheory
open scoped BigOperators Matrix

noncomputable def metricScalarCurvature {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, q x i j * connectionRicci (leviCivitaConnection (fun y => (q y)⁻¹)) i j x

noncomputable def einsteinHilbertDensity {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (sign Λ : ℝ) (x : Fin n → ℝ) : ℝ :=
  metricVolume (fun y => (q y)⁻¹) sign x * (metricScalarCurvature q x - 2*Λ)

noncomputable def einsteinHilbertAction {n : ℕ} (a b : Fin n → ℝ)
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (sign Λ : ℝ) : ℝ :=
  ∫ x in Set.Icc a b, einsteinHilbertDensity q sign Λ x

noncomputable def metricParameterD {n : ℕ}
    (q : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => parameterD (fun ε y => q ε y i j) t x

theorem joint_connectionRicci_contDiff {n : ℕ}
    (Γ : ℝ → Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hΓ : ∀ a b c, ContDiff ℝ 2 (fun p : ℝ × (Fin n → ℝ) => Γ p.1 a b c p.2))
    (i j : Fin n) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin n → ℝ) => connectionRicci (Γ p.1) i j p.2) := by
  unfold connectionRicci
  apply ContDiff.sum
  intro k _
  apply ((joint_partialD_contDiff (r := 1) (fun ε y => Γ ε k i j y) (hΓ k i j) k).sub
    (joint_partialD_contDiff (r := 1) (fun ε y => Γ ε k i k y) (hΓ k i k) j)).add
  apply ContDiff.sum
  intro l _
  exact (((hΓ k k l).of_le (by norm_num)).mul ((hΓ l i j).of_le (by norm_num))).sub
    (((hΓ k j l).of_le (by norm_num)).mul ((hΓ l i k).of_le (by norm_num)))

theorem joint_einsteinHilbertDensity_contDiff {n : ℕ}
    (q : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (sign Λ : ℝ)
    (hq : ∀ i j, ContDiff ℝ 3 (fun p : ℝ × (Fin n → ℝ) => q p.1 p.2 i j))
    (hdet : ∀ ε x, (q ε x).det ≠ 0) (hpos : ∀ ε x, 0 < sign / (q ε x).det) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin n → ℝ) => einsteinHilbertDensity (q p.1) sign Λ p.2) := by
  have hg := matrix_inv_field_contDiff 3 (fun p : ℝ × (Fin n → ℝ) => q p.1 p.2) hq
    (fun p => hdet p.1 p.2)
  have hgdet (ε : ℝ) (x : Fin n → ℝ) : ((q ε x)⁻¹).det ≠ 0 := by
    simpa only [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ne_eq, inv_eq_zero] using hdet ε x
  have hΓ := joint_leviCivita_contDiff (r := 2) (fun ε x => (q ε x)⁻¹) hg hgdet
  have hvol : ContDiff ℝ 1 (fun p : ℝ × (Fin n → ℝ) =>
      metricVolume (fun y => (q p.1 y)⁻¹) sign p.2) := by
    apply (contDiff_const.mul (matrix_det_field_contDiff 1
      (fun p : ℝ × (Fin n → ℝ) => (q p.1 p.2)⁻¹)
      (fun i j => (hg i j).of_le (by norm_num)))).sqrt
    intro p
    simpa only [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← div_eq_mul_inv] using (hpos p.1 p.2).ne'
  apply hvol.mul
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact ((hq i j).of_le (by norm_num)).mul (joint_connectionRicci_contDiff (fun ε => leviCivitaConnection (fun y => (q ε y)⁻¹)) hΓ i j)

/-- The pointwise derivative consists of the inverse-metric and volume
terms plus the actual contracted Ricci variation. -/
theorem einsteinHilbertDensity_family_hasDerivAt {n : ℕ}
    (q : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (sign Λ : ℝ)
    (hq : ∀ i j, ContDiff ℝ 3 (fun p : ℝ × (Fin n → ℝ) => q p.1 p.2 i j))
    (hdet : ∀ ε x, (q ε x).det ≠ 0) (hpos : ∀ ε x, 0 < sign / (q ε x).det)
    (t : ℝ) (x : Fin n → ℝ) :
    HasDerivAt (fun ε => einsteinHilbertDensity (q ε) sign Λ x)
      (metricVolume (fun y => (q t y)⁻¹) sign x *
        ((∑ i, ∑ j, metricParameterD q t x i j *
          connectionRicci (leviCivitaConnection (fun y => (q t y)⁻¹)) i j x) -
          (1/2 : ℝ) * Matrix.trace ((q t x)⁻¹ * metricParameterD q t x) *
            (metricScalarCurvature (q t) x - 2*Λ)) +
       metricVolume (fun y => (q t y)⁻¹) sign x *
         (∑ i, ∑ j, q t x i j * ricciLinearVariation
           (leviCivitaConnection (fun y => (q t y)⁻¹))
           (connectionParameterD (fun ε => leviCivitaConnection (fun y => (q ε y)⁻¹)) t) i j x)) t := by
  letI : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.normedSpace
  have hdq (i j : Fin n) := parameterD_hasDerivAt (fun ε y => q ε y i j)
    ((hq i j).differentiable (by norm_num)) t x
  have hqm : HasDerivAt (fun ε => q ε x) (metricParameterD q t x) t :=
    hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (fun j => hdq i j))
  have hvol := inverse_metric_volume_hasDerivAt _ _ t sign hqm (hdet t x) (hpos t x)
  have hg := matrix_inv_field_contDiff 3 (fun p : ℝ × (Fin n → ℝ) => q p.1 p.2) hq
    (fun p => hdet p.1 p.2)
  have hgdet (ε : ℝ) (y : Fin n → ℝ) : ((q ε y)⁻¹).det ≠ 0 := by
    simpa only [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ne_eq, inv_eq_zero] using hdet ε y
  have hR (i j : Fin n) := metricRicci_family_hasDerivAt
    (fun ε y => (q ε y)⁻¹) hg hgdet t i j x
  have hs := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.sum (u := Finset.univ) (fun j _ => (hdq i j).mul (hR i j)))
  have hmain := hvol.mul (hs.sub_const (2*Λ))
  convert hmain using 1
  simp only [einsteinHilbertDensity, metricScalarCurvature, metricVolume, metricParameterD,
    Finset.sum_add_distrib]
  ring

/-- Continuity of the actual linearized curvature follows from one derivative
of the connection variation. -/
theorem ricciLinearVariation_continuous {n : ℕ}
    (Γ C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hΓ : ∀ a b c, Continuous (Γ a b c)) (hC : ∀ a b c, ContDiff ℝ 1 (C a b c))
    (i j : Fin n) : Continuous (ricciLinearVariation Γ C i j) := by
  unfold ricciLinearVariation
  apply continuous_finset_sum
  intro k _
  apply ((continuous_partialD _ (hC k i j) k).sub
    (continuous_partialD _ (hC k i k) j)).add
  apply continuous_finset_sum
  intro l _
  exact ((((hC k k l).continuous.mul (hΓ l i j)).add
    ((hΓ k k l).mul (hC l i j).continuous))).sub
    ((((hC k j l).continuous.mul (hΓ l i k)).add
    ((hΓ k j l).mul (hC l i k).continuous)))

/-- The full action derivative after the derived Palatini boundary term
vanishes. The boundary condition here is on the actual connection derivative;
compact metric tests imply it through locality. -/
theorem einsteinHilbertAction_family_hasDerivAt {n : ℕ}
    (a b : Fin (n+1) → ℝ) (hab : a ≤ b)
    (q : ℝ → (Fin (n+1) → ℝ) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (sign Λ : ℝ)
    (hq : ∀ i j, ContDiff ℝ 3 (fun p : ℝ × (Fin (n+1) → ℝ) => q p.1 p.2 i j))
    (hdet : ∀ ε x, (q ε x).det ≠ 0) (hpos : ∀ ε x, 0 < sign / (q ε x).det)
    (hsym : ∀ ε x i j, q ε x i j = q ε x j i)
    (hb : ∀ i j k l x, x l = a l ∨ x l = b l →
      connectionParameterD (fun ε => leviCivitaConnection (fun y => (q ε y)⁻¹)) 0 i j k x = 0) :
    HasDerivAt (fun ε => einsteinHilbertAction a b (q ε) sign Λ)
      (∫ x in Set.Icc a b, metricVolume (fun y => (q 0 y)⁻¹) sign x *
        ((∑ i, ∑ j, metricParameterD q 0 x i j *
          connectionRicci (leviCivitaConnection (fun y => (q 0 y)⁻¹)) i j x) -
          (1/2 : ℝ) * Matrix.trace ((q 0 x)⁻¹ * metricParameterD q 0 x) *
            (metricScalarCurvature (q 0) x - 2*Λ))) 0 := by
  have hslice : ContDiff ℝ 3 (fun x : Fin (n+1) → ℝ => ((0 : ℝ),x)) :=
    contDiff_const.prodMk contDiff_id
  let g := fun ε x => (q ε x)⁻¹
  let Γ := fun ε => leviCivitaConnection (g ε)
  let C := connectionParameterD Γ 0
  let V := metricVolume (g 0) sign
  let P := fun x => V x * (∑ i, ∑ j, q 0 x i j * ricciLinearVariation (Γ 0) C i j x)
  let B := fun x => V x * ((∑ i, ∑ j, metricParameterD q 0 x i j *
    connectionRicci (Γ 0) i j x) - (1/2 : ℝ) *
      Matrix.trace ((q 0 x)⁻¹ * metricParameterD q 0 x) * (metricScalarCurvature (q 0) x - 2*Λ))
  have hg := matrix_inv_field_contDiff 3 (fun p : ℝ × (Fin (n+1) → ℝ) => q p.1 p.2) hq
    (fun p => hdet p.1 p.2)
  have hgdet (ε : ℝ) (x : Fin (n+1) → ℝ) : (g ε x).det ≠ 0 := by
    simpa only [g, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ne_eq, inv_eq_zero] using hdet ε x
  have hΓ (i j k : Fin (n+1)) : ContDiff ℝ 2
      (fun p : ℝ × (Fin (n+1) → ℝ) => Γ p.1 i j k p.2) :=
    joint_leviCivita_contDiff (r := 2) g hg hgdet i j k
  have hC : ∀ i j k, ContDiff ℝ 1 (C i j k) := connectionParameterD_contDiff Γ hΓ 0
  have hg0 (i j : Fin (n+1)) : ContDiff ℝ 1 (fun x => g 0 x i j) := by
    simpa only [Function.comp_def] using ((hg i j).comp hslice).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hgpos (x : Fin (n+1) → ℝ) : 0 < sign * (g 0 x).det := by
    simpa only [g, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← div_eq_mul_inv] using hpos 0 x
  have hgsym := inverse_metric_symmetric (q 0) (hsym 0)
  have hv : Continuous V := (metric_volume_contDiff (g 0) sign hg0 hgpos).continuous
  have hΓ0 (i j k) : Continuous (Γ 0 i j k) := by
    simpa only [Function.comp_def] using (hΓ i j k).continuous.comp hslice.continuous
  have hP : Continuous P := by
    apply hv.mul
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    exact ((hq i j).continuous.comp hslice.continuous).mul
      (ricciLinearVariation_continuous (Γ 0) C hΓ0 hC i j)
  have hzero : (∫ x in Set.Icc a b, P x) = 0 := by
    have hp := contracted_palatini_integral_zero a b hab (g 0) sign hg0 hgpos hgsym C hC
      (connectionParameterD_symmetric Γ (fun ε => leviCivita_torsion_free (g ε)
        (inverse_metric_symmetric (q ε) (hsym ε))) 0) hb
    have hi (x : Fin (n+1) → ℝ) : (g 0 x)⁻¹ = q 0 x :=
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet 0 x))
    simp_rw [hi] at hp
    exact hp
  let F := fun ε x => einsteinHilbertDensity (q ε) sign Λ x
  have hF := joint_einsteinHilbertDensity_contDiff q sign Λ hq hdet hpos
  have hD : Continuous (parameterD F 0) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (joint_parameterD_contDiff (r := 0) F hF).continuous.comp hslice.continuous
  have he (x) : parameterD F 0 x = B x + P x :=
    (einsteinHilbertDensity_family_hasDerivAt q sign Λ hq hdet hpos 0 x).deriv
  have hB : Continuous B := by
    have he' : B = fun x => parameterD F 0 x - P x := by
      funext x
      rw [he]
      ring
    rw [he']
    exact hD.sub hP
  have hd := box_parameter_integral_hasDerivAt F hF a b
  have hInt : (∫ x in Set.Icc a b, parameterD F 0 x) = ∫ x in Set.Icc a b, B x := by
    simp_rw [he]
    rw [integral_add hB.integrableOn_Icc hP.integrableOn_Icc, hzero, add_zero]
  rw [hInt] at hd
  exact hd

end TongWorld
