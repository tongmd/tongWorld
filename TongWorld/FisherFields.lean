import TongWorld.BoxVariation
import TongWorld.MultidimensionalFields

/-! # Fisher variation in arbitrary positive finite dimension

The domain is a Euclidean rectangular box. Variations vanish on its boundary
hyperplanes; integration by parts is a consequence of the proved box theorem. -/
namespace TongWorld
open MeasureTheory
open scoped BigOperators

noncomputable def boxAmplitudeFisher {n : ℕ} (a b : Fin n → ℝ)
    (R : (Fin n → ℝ) → ℝ) : ℝ :=
  4 * ∫ x in Set.Icc a b, ∑ i, partialD R i x ^ 2

noncomputable def boxDensityFisher {n : ℕ} (a b : Fin n → ℝ)
    (ρ : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x in Set.Icc a b, (∑ i, partialD ρ i x ^ 2) / ρ x

theorem partialD_add_const_mul {n : ℕ} (R η : (Fin n → ℝ) → ℝ)
    (hR : Differentiable ℝ R) (hη : Differentiable ℝ η) (ε : ℝ)
    (i : Fin n) (x : Fin n → ℝ) :
    partialD (fun y => R y + ε * η y) i x = partialD R i x + ε * partialD η i x := by
  have hd := ((hR x).hasFDerivAt.add ((hη x).hasFDerivAt.const_mul ε)).fderiv
  unfold partialD
  rw [hd]
  simp

theorem boxFisher_amplitude_identity {n : ℕ} (a b : Fin n → ℝ)
    (R : (Fin n → ℝ) → ℝ) (hR : Differentiable ℝ R) (hn : ∀ x, R x ≠ 0) :
    boxDensityFisher a b (fun x => R x ^ 2) = boxAmplitudeFisher a b R := by
  have hd (i : Fin n) (x : Fin n → ℝ) :
      partialD (fun y => R y ^ 2) i x = 2 * R x * partialD R i x := by
    unfold partialD
    simp only [pow_two]
    rw [((hR x).hasFDerivAt.mul (hR x).hasFDerivAt).fderiv]
    simp
    ring
  unfold boxDensityFisher boxAmplitudeFisher
  simp_rw [hd]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Finset.sum_div]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hn x]
  ring

theorem boxFisher_perturbation {n : ℕ} (a b : Fin n → ℝ)
    (R η : (Fin n → ℝ) → ℝ) (hR : ContDiff ℝ 1 R) (hη : ContDiff ℝ 1 η) (ε : ℝ) :
    boxAmplitudeFisher a b (fun x => R x + ε * η x) =
      4 * ((∫ x in Set.Icc a b, ∑ i, partialD R i x ^ 2) +
        2 * ε * (∫ x in Set.Icc a b, ∑ i, partialD R i x * partialD η i x) +
          ε ^ 2 * (∫ x in Set.Icc a b, ∑ i, partialD η i x ^ 2)) := by
  have hiR : IntegrableOn (fun x => ∑ i, partialD R i x ^ 2) (Set.Icc a b) :=
    (continuous_finset_sum _ (fun i _ => (continuous_partialD R hR i).pow 2)).integrableOn_Icc
  have hiη : IntegrableOn (fun x => ∑ i, partialD η i x ^ 2) (Set.Icc a b) :=
    (continuous_finset_sum _ (fun i _ => (continuous_partialD η hη i).pow 2)).integrableOn_Icc
  have hiC : IntegrableOn (fun x => ∑ i, partialD R i x * partialD η i x) (Set.Icc a b) :=
    (continuous_finset_sum _ (fun i _ => (continuous_partialD R hR i).mul
      (continuous_partialD η hη i))).integrableOn_Icc
  have he (x : Fin n → ℝ) : (∑ i, partialD (fun y => R y + ε * η y) i x ^ 2) =
      ((∑ i, partialD R i x ^ 2) +
        (2 * ε) * (∑ i, partialD R i x * partialD η i x)) +
        ε ^ 2 * (∑ i, partialD η i x ^ 2) := by
    simp_rw [partialD_add_const_mul R η (hR.differentiable (by norm_num))
      (hη.differentiable (by norm_num))]
    calc
      _ = ∑ i, ((partialD R i x ^ 2 + (2 * ε) * (partialD R i x * partialD η i x)) +
          ε ^ 2 * partialD η i x ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold boxAmplitudeFisher
  simp_rw [he]
  have hs := integral_add (hiR.add (hiC.const_mul (2 * ε))) (hiη.const_mul (ε ^ 2))
  simp only [Pi.add_apply] at hs
  rw [hs, integral_add hiR (hiC.const_mul (2 * ε)), integral_const_mul, integral_const_mul]

theorem boxFisher_hasDerivAt {n : ℕ} (a b : Fin n → ℝ)
    (R η : (Fin n → ℝ) → ℝ) (hR : ContDiff ℝ 1 R) (hη : ContDiff ℝ 1 η) :
    HasDerivAt (fun ε => boxAmplitudeFisher a b (fun x => R x + ε * η x))
      (8 * ∫ x in Set.Icc a b, ∑ i, partialD R i x * partialD η i x) 0 := by
  have hf := fun ε => boxFisher_perturbation a b R η hR hη ε
  have he := funext hf
  rw [he]
  have hd := (((hasDerivAt_const (0 : ℝ) (∫ x in Set.Icc a b, ∑ i, partialD R i x ^ 2)).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const
        (∫ x in Set.Icc a b, ∑ i, partialD R i x * partialD η i x))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
        (∫ x in Set.Icc a b, ∑ i, partialD η i x ^ 2))).const_mul 4
  convert hd using 1
  simp only [id_eq]
  ring

/-- The arbitrary-dimensional Fisher first variation. Each second derivative
is obtained from the actual derivative of a coordinate derivative, and every
boundary integration step is proved by the box divergence theorem. -/
theorem boxFisher_first_variation {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : a ≤ b)
    (R η : (Fin (n + 1) → ℝ) → ℝ) (hR : ContDiff ℝ 2 R) (hη : ContDiff ℝ 1 η)
    (hb : ∀ i x, x i = a i ∨ x i = b i → η x = 0) :
    HasDerivAt (fun ε => boxAmplitudeFisher a b (fun x => R x + ε * η x))
      (-8 * ∫ x in Set.Icc a b, η x * (∑ i, partialD (partialD R i) i x)) 0 := by
  have hR₁ : ContDiff ℝ 1 R := hR.of_le (by norm_num)
  have hRi (i : Fin (n + 1)) : ContDiff ℝ 1 (partialD R i) :=
    (hR.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hiC (i : Fin (n + 1)) :
      IntegrableOn (fun x => partialD R i x * partialD η i x) (Set.Icc a b) :=
    ((hRi i).continuous.mul (continuous_partialD η hη i)).integrableOn_Icc
  have hiL (i : Fin (n + 1)) :
      IntegrableOn (fun x => η x * partialD (partialD R i) i x) (Set.Icc a b) :=
    (hη.continuous.mul (continuous_partialD _ (hRi i) i)).integrableOn_Icc
  have hp (i : Fin (n + 1)) := box_integration_by_parts a b hab (partialD R i) η
    (hRi i) hη i (hb i)
  have hc : (∫ x in Set.Icc a b, ∑ i, partialD R i x * partialD η i x) =
      -(∫ x in Set.Icc a b, η x * (∑ i, partialD (partialD R i) i x)) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum _ (fun i _ => hiC i), integral_finset_sum _ (fun i _ => hiL i)]
    simp_rw [hp]
    exact Finset.sum_neg_distrib
  have hd := boxFisher_hasDerivAt a b R η hR₁ hη
  rw [hc] at hd
  convert hd using 1
  ring

end TongWorld
