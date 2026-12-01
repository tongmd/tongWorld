import TongWorld.ClassicalFields
import TongWorld.QuadraticVariation
import TongWorld.FisherFields

/-! # Flat Maxwell equations and their variational action

The signature weights are constant diagonal inverse-metric coefficients. The
usual Minkowski convention is obtained with one positive and three negative
weights. All derivatives act on continuous-space fields. -/
namespace TongWorld
open MeasureTheory
open scoped BigOperators

theorem partialD_weighted_sum {n : ℕ} {I : Type*} [Fintype I]
    (w : I → ℝ) (f : I → (Fin n → ℝ) → ℝ)
    (hf : ∀ k, Differentiable ℝ (f k)) (i : Fin n) (x : Fin n → ℝ) :
    partialD (fun y => ∑ k, w k * f k y) i x = ∑ k, w k * partialD (f k) i x := by
  have hd := (HasFDerivAt.sum (u := Finset.univ) (fun k _ =>
    ((hf k x).hasFDerivAt.const_mul (w k)))).fderiv
  unfold partialD
  rw [hd]
  simp

noncomputable def gaugeDivergence {n : ℕ} (σ : Fin n → ℝ)
    (A : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, σ i * partialD (A i) i x

noncomputable def flatWaveOperator {n : ℕ} (σ : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, σ i * partialD (partialD f i) i x

noncomputable def maxwellResidual {n : ℕ} (σ : Fin n → ℝ)
    (A : Fin n → (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, σ i * partialD (fieldStrength A i j) i x

/-- Expansion of the source-free Maxwell operator into the wave operator and
gradient of the Lorenz gauge divergence, using actual C² mixed derivatives. -/
theorem maxwell_wave_decomposition {n : ℕ} (σ : Fin n → ℝ)
    (A : Fin n → (Fin n → ℝ) → ℝ) (hA : ∀ i, ContDiff ℝ 2 (A i))
    (j : Fin n) (x : Fin n → ℝ) :
    maxwellResidual σ A j x = flatWaveOperator σ (A j) x - partialD (gaugeDivergence σ A) j x := by
  unfold maxwellResidual flatWaveOperator gaugeDivergence
  rw [partialD_weighted_sum σ (fun i => partialD (A i) i)
    (fun i => (contDiff_partialD _ (hA i) i).differentiable (by norm_num))]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold fieldStrength
  rw [partialD_sub _ _ ((contDiff_partialD _ (hA j) i).differentiable (by norm_num))
      ((contDiff_partialD _ (hA i) j).differentiable (by norm_num)),
    partialD_commute (A i) (hA i) i j x]
  ring

theorem maxwell_lorenz_gauge {n : ℕ} (σ : Fin n → ℝ)
    (A : Fin n → (Fin n → ℝ) → ℝ) (hA : ∀ i, ContDiff ℝ 2 (A i))
    (hg : ∀ x, gaugeDivergence σ A x = 0) (j : Fin n) (x : Fin n → ℝ) :
    maxwellResidual σ A j x = flatWaveOperator σ (A j) x := by
  rw [maxwell_wave_decomposition σ A hA j x, funext hg]
  simp [partialD]

theorem fieldStrength_add_const_mul {n : ℕ}
    (A B : Fin n → (Fin n → ℝ) → ℝ)
    (hA : ∀ i, Differentiable ℝ (A i)) (hB : ∀ i, Differentiable ℝ (B i))
    (ε : ℝ) (i j : Fin n) (x : Fin n → ℝ) :
    fieldStrength (fun k y => A k y + ε * B k y) i j x =
      fieldStrength A i j x + ε * fieldStrength B i j x := by
  unfold fieldStrength
  rw [partialD_add_const_mul _ _ (hA j) (hB j), partialD_add_const_mul _ _ (hA i) (hB i)]
  ring

noncomputable def maxwellAction {n : ℕ} (a b : Fin n → ℝ) (σ : Fin n → ℝ)
    (A : Fin n → (Fin n → ℝ) → ℝ) : ℝ :=
  quadraticFieldAction (volume.restrict (Set.Icc a b))
    (fun ij : Fin n × Fin n => -(σ ij.1 * σ ij.2) / 4)
    (fun ij => fieldStrength A ij.1 ij.2)

theorem maxwellAction_first_variation_raw {n : ℕ} (a b : Fin n → ℝ) (σ : Fin n → ℝ)
    (A η : Fin n → (Fin n → ℝ) → ℝ)
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hη : ∀ i, ContDiff ℝ 2 (η i)) :
    HasDerivAt (fun ε => maxwellAction a b σ (fun i x => A i x + ε * η i x))
      (2 * ∑ ij : Fin n × Fin n, (-(σ ij.1 * σ ij.2) / 4) *
        ∫ x in Set.Icc a b, fieldStrength A ij.1 ij.2 x * fieldStrength η ij.1 ij.2 x) 0 := by
  have hF (i j : Fin n) := (fieldStrength_contDiff A hA i j).continuous
  have hG (i j : Fin n) := (fieldStrength_contDiff η hη i j).continuous
  have he : (fun ε => maxwellAction a b σ (fun i x => A i x + ε * η i x)) =
      fun ε => quadraticFieldAction (volume.restrict (Set.Icc a b))
        (fun ij : Fin n × Fin n => -(σ ij.1 * σ ij.2) / 4)
        (fun ij x => fieldStrength A ij.1 ij.2 x + ε * fieldStrength η ij.1 ij.2 x) := by
    funext ε
    unfold maxwellAction
    congr 1
    funext ij x
    exact fieldStrength_add_const_mul A η
      (fun i => (hA i).differentiable (by norm_num))
      (fun i => (hη i).differentiable (by norm_num)) ε ij.1 ij.2 x
  rw [he]
  exact quadraticFieldAction_hasDerivAt _ _ _ _
    (fun ij => ((hF ij.1 ij.2).pow 2).integrableOn_Icc)
    (fun ij => ((hF ij.1 ij.2).mul (hG ij.1 ij.2)).integrableOn_Icc)
    (fun ij => ((hG ij.1 ij.2).pow 2).integrableOn_Icc)

/-- First variation of the actual Maxwell action in an arbitrary-dimensional
box. Antisymmetry and proved integration by parts yield the Maxwell divergence
paired with the test potential. -/
theorem maxwellAction_first_variation {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : a ≤ b)
    (σ : Fin (n + 1) → ℝ) (A η : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hη : ∀ i, ContDiff ℝ 2 (η i))
    (hb : ∀ j i x, x i = a i ∨ x i = b i → η j x = 0) :
    HasDerivAt (fun ε => maxwellAction a b σ (fun i x => A i x + ε * η i x))
      (∑ ij : Fin (n + 1) × Fin (n + 1), σ ij.1 * σ ij.2 *
        ∫ x in Set.Icc a b, η ij.2 x * partialD (fieldStrength A ij.1 ij.2) ij.1 x) 0 := by
  let B := fun i j => ∫ x in Set.Icc a b, η j x * partialD (fieldStrength A i j) i x
  have hp (i j : Fin (n + 1)) :
      (∫ x in Set.Icc a b, fieldStrength A i j x * fieldStrength η i j x) = -B i j - B j i := by
    have hFi := fieldStrength_contDiff A hA i j
    have hηi : ContDiff ℝ 1 (η i) := (hη i).of_le (by norm_num)
    have hηj : ContDiff ℝ 1 (η j) := (hη j).of_le (by norm_num)
    have hleft := box_integration_by_parts a b hab (fieldStrength A i j) (η j) hFi hηj i (hb j i)
    have hright := box_integration_by_parts a b hab (fieldStrength A i j) (η i) hFi hηi j (hb i j)
    have hanti : fieldStrength A i j = fun x => -fieldStrength A j i x := by
      funext x
      exact fieldStrength_antisymmetric A j i x
    have hc : (∫ x in Set.Icc a b, η i x * partialD (fieldStrength A i j) j x) = -B j i := by
      rw [hanti]
      simp only [partialD, fderiv_neg, ContinuousLinearMap.neg_apply, mul_neg, integral_neg, B]
    have hi₁ : IntegrableOn (fun x => fieldStrength A i j x * partialD (η j) i x) (Set.Icc a b) :=
      (hFi.continuous.mul (continuous_partialD _ hηj i)).integrableOn_Icc
    have hi₂ : IntegrableOn (fun x => fieldStrength A i j x * partialD (η i) j x) (Set.Icc a b) :=
      (hFi.continuous.mul (continuous_partialD _ hηi j)).integrableOn_Icc
    change (∫ x in Set.Icc a b, fieldStrength A i j x *
      (partialD (η j) i x - partialD (η i) j x)) = _
    simp_rw [mul_sub]
    rw [integral_sub hi₁ hi₂, hleft, hright, hc]
    dsimp [B]
    ring
  have hswap : (∑ ij : Fin (n + 1) × Fin (n + 1), σ ij.1 * σ ij.2 * B ij.2 ij.1) =
      ∑ ij : Fin (n + 1) × Fin (n + 1), σ ij.1 * σ ij.2 * B ij.1 ij.2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hd := maxwellAction_first_variation_raw a b σ A η hA hη
  simp_rw [hp] at hd
  have hv : (2 * ∑ ij : Fin (n + 1) × Fin (n + 1),
      (-(σ ij.1 * σ ij.2) / 4) * (-B ij.1 ij.2 - B ij.2 ij.1)) =
      ∑ ij : Fin (n + 1) × Fin (n + 1), σ ij.1 * σ ij.2 * B ij.1 ij.2 := by
    calc
      _ = (1 / 2 : ℝ) * ((∑ ij : Fin (n + 1) × Fin (n + 1), σ ij.1 * σ ij.2 * B ij.1 ij.2) +
          (∑ ij : Fin (n + 1) × Fin (n + 1), σ ij.1 * σ ij.2 * B ij.2 ij.1)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro ij _
        ring
      _ = _ := by rw [hswap]; ring
  rw [hv] at hd
  exact hd

end TongWorld
