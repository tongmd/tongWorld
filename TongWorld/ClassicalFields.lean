import TongWorld.BoxVariation

/-! # Actual flat-space gauge-field derivatives

The fields are functions on continuous finite-dimensional space. Mixed partials
commute by the C² Fréchet derivative theorem, rather than by an assumed formal
derivative algebra. -/
namespace TongWorld
open scoped BigOperators

theorem contDiff_partialD {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (i : Fin n) : ContDiff ℝ 1 (partialD f i) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem partialD_second_fderiv {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (i j : Fin n) (x : Fin n → ℝ) :
    partialD (partialD f j) i x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold partialD
  rw [fderiv_clm_apply (hd x) (differentiableAt_const (Pi.single j (1 : ℝ)))]
  simp

theorem partialD_commute {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (i j : Fin n) (x : Fin n → ℝ) :
    partialD (partialD f j) i x = partialD (partialD f i) j x := by
  rw [partialD_second_fderiv f hf, partialD_second_fderiv f hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem partialD_add {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin n) (x : Fin n → ℝ) :
    partialD (fun y => f y + g y) i x = partialD f i x + partialD g i x := by
  unfold partialD
  rw [fderiv_add (hf x) (hg x)]
  simp

theorem partialD_sub {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin n) (x : Fin n → ℝ) :
    partialD (fun y => f y - g y) i x = partialD f i x - partialD g i x := by
  unfold partialD
  rw [fderiv_sub (hf x) (hg x)]
  simp

noncomputable def fieldStrength {n : ℕ} (A : Fin n → (Fin n → ℝ) → ℝ)
    (i j : Fin n) (x : Fin n → ℝ) : ℝ := partialD (A j) i x - partialD (A i) j x

theorem fieldStrength_antisymmetric {n : ℕ} (A : Fin n → (Fin n → ℝ) → ℝ)
    (i j : Fin n) (x : Fin n → ℝ) : fieldStrength A j i x = -fieldStrength A i j x := by
  unfold fieldStrength
  ring

theorem fieldStrength_contDiff {n : ℕ} (A : Fin n → (Fin n → ℝ) → ℝ)
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (i j : Fin n) : ContDiff ℝ 1 (fieldStrength A i j) :=
  (contDiff_partialD _ (hA j) i).sub (contDiff_partialD _ (hA i) j)

/-- Gauge invariance is a theorem about actual derivatives of a C² gauge
function. It does not assume a commutative symbolic derivative operation. -/
theorem fieldStrength_gauge_invariant {n : ℕ} (A : Fin n → (Fin n → ℝ) → ℝ)
    (hA : ∀ i, Differentiable ℝ (A i)) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ 2 χ) (i j : Fin n) (x : Fin n → ℝ) :
    fieldStrength (fun k y => A k y + partialD χ k y) i j x = fieldStrength A i j x := by
  unfold fieldStrength
  rw [partialD_add _ _ (hA j) ((contDiff_partialD χ hχ j).differentiable (by norm_num)),
    partialD_add _ _ (hA i) ((contDiff_partialD χ hχ i).differentiable (by norm_num)),
    partialD_commute χ hχ i j x]
  ring

/-- The homogeneous Maxwell/Bianchi identity for every C² vector potential in
arbitrary finite dimension. -/
theorem fieldStrength_bianchi {n : ℕ} (A : Fin n → (Fin n → ℝ) → ℝ)
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (i j k : Fin n) (x : Fin n → ℝ) :
    partialD (fieldStrength A j k) i x + partialD (fieldStrength A k i) j x +
      partialD (fieldStrength A i j) k x = 0 := by
  unfold fieldStrength
  rw [partialD_sub _ _ ((contDiff_partialD _ (hA k) j).differentiable (by norm_num))
      ((contDiff_partialD _ (hA j) k).differentiable (by norm_num)),
    partialD_sub _ _ ((contDiff_partialD _ (hA i) k).differentiable (by norm_num))
      ((contDiff_partialD _ (hA k) i).differentiable (by norm_num)),
    partialD_sub _ _ ((contDiff_partialD _ (hA j) i).differentiable (by norm_num))
      ((contDiff_partialD _ (hA i) j).differentiable (by norm_num))]
  rw [partialD_commute (A k) (hA k) i j x,
    partialD_commute (A j) (hA j) i k x,
    partialD_commute (A i) (hA i) j k x]
  ring

end TongWorld
