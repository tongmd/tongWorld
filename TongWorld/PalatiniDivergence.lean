import TongWorld.TensorContractions

/-! # Contracted Palatini divergence and its actual boundary cancellation -/
namespace TongWorld
open MeasureTheory
open scoped BigOperators Matrix

theorem inverse_metric_component_compatible {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hg : ∀ i j, ContDiff ℝ 1 (fun y => g y i j))
    (hdet : ∀ x, (g x).det ≠ 0) (hsym : ∀ x i j, g x i j = g x j i)
    (k a b : Fin n) (x : Fin n → ℝ) :
    partialD (fun y => ((g y)⁻¹) a b) k x =
      -((∑ l, leviCivitaConnection g a k l x * ((g x)⁻¹) l b) +
        (∑ l, leviCivitaConnection g b k l x * ((g x)⁻¹) a l)) := by
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a b)
    (inverse_metric_compatible_matrix g hg hdet hsym k x)
  simpa only [matrixPartial, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, connectionMatrix, mul_comm] using he

theorem inverse_metric_symmetric {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ x i j, g x i j = g x j i) (x : Fin n → ℝ) (a b : Fin n) :
    ((g x)⁻¹) a b = ((g x)⁻¹) b a := by
  have ht : (g x)ᵀ = g x := by
    ext i j
    exact hsym x j i
  have hi : ((g x)⁻¹)ᵀ = (g x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, ht]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M b a) hi

theorem palatiniVector_contDiff {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hq : ∀ i j, ContDiff ℝ 1 (fun y => q y i j))
    (hC : ∀ a b c, ContDiff ℝ 1 (C a b c)) (a : Fin n) :
    ContDiff ℝ 1 (palatiniVector q C a) :=
  (ContDiff.sum (fun i _ => ContDiff.sum (fun j _ => (hq i j).mul (hC a i j)))).sub
    (ContDiff.sum (fun i _ => (hq a i).mul (ContDiff.sum (fun j _ => hC j i j))))

/-- The full contracted Palatini term equals the ordinary divergence of
an explicit vector density, for the actual metric and Levi–Civita connection. -/
theorem contracted_palatini_volume_divergence {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (sign : ℝ)
    (hg : ∀ i j, ContDiff ℝ 1 (fun y => g y i j))
    (hpos : ∀ x, 0 < sign * (g x).det) (hsym : ∀ x i j, g x i j = g x j i)
    (C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hC : ∀ a b c, ContDiff ℝ 1 (C a b c))
    (hCsym : ∀ a b c x, C a b c x = C a c b x) (x : Fin n → ℝ) :
    metricVolume g sign x * (∑ i, ∑ j, ((g x)⁻¹) i j *
      ricciLinearVariation (leviCivitaConnection g) C i j x) =
      ∑ k, partialD (fun y => metricVolume g sign y *
        palatiniVector (fun z => (g z)⁻¹) C k y) k x := by
  have hdet : ∀ x, (g x).det ≠ 0 := by
    intro x hz
    have hp := hpos x
    rw [hz, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hq := matrix_inv_field_contDiff 1 g hg hdet
  have hV := fun a => (palatiniVector_contDiff (fun y => (g y)⁻¹) C hq hC a).differentiable (by norm_num)
  have he := contractedRicci_covariantDivergence (fun y => (g y)⁻¹)
    (leviCivitaConnection g) C (fun i j => (hq i j).differentiable (by norm_num))
    (fun a b c => (hC a b c).differentiable (by norm_num))
    (inverse_metric_component_compatible g hg hdet hsym)
    (inverse_metric_symmetric g hsym) (leviCivita_torsion_free g hsym) hCsym x
  rw [metric_weighted_divergence g sign hg hpos hsym _ hV]
  exact congrArg (fun r : ℝ => metricVolume g sign x * r) he

/-- The actual integral of the contracted Palatini term vanishes for test
connection variations with zero boundary values. This proves the boundary
cancellation through the divergence theorem. -/
theorem contracted_palatini_integral_zero {n : ℕ}
    (a b : Fin (n+1) → ℝ) (hab : a ≤ b)
    (g : (Fin (n+1) → ℝ) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (sign : ℝ)
    (hg : ∀ i j, ContDiff ℝ 1 (fun y => g y i j))
    (hpos : ∀ x, 0 < sign * (g x).det) (hsym : ∀ x i j, g x i j = g x j i)
    (C : Fin (n+1) → Fin (n+1) → Fin (n+1) → (Fin (n+1) → ℝ) → ℝ)
    (hC : ∀ a b c, ContDiff ℝ 1 (C a b c))
    (hCsym : ∀ a b c x, C a b c x = C a c b x)
    (hb : ∀ i j k l x, x l = a l ∨ x l = b l → C i j k x = 0) :
    (∫ x in Set.Icc a b, metricVolume g sign x *
      (∑ i, ∑ j, ((g x)⁻¹) i j * ricciLinearVariation (leviCivitaConnection g) C i j x)) = 0 := by
  have hdet : ∀ x, (g x).det ≠ 0 := by
    intro x hz
    have hp := hpos x
    rw [hz, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hq := matrix_inv_field_contDiff 1 g hg hdet
  let W := fun k y => metricVolume g sign y * palatiniVector (fun z => (g z)⁻¹) C k y
  have hW (k : Fin (n+1)) : ContDiff ℝ 1 (W k) :=
    (metric_volume_contDiff g sign hg hpos).mul (palatiniVector_contDiff _ C hq hC k)
  have hboundary (k : Fin (n+1)) (x : Fin (n+1) → ℝ)
      (hx : x k = a k ∨ x k = b k) : W k x = 0 := by
    unfold W palatiniVector contractConnectionTensor raiseCovector tensorConnectionTrace
    simp_rw [hb _ _ _ k x hx]
    simp
  simp_rw [contracted_palatini_volume_divergence g sign hg hpos hsym C hC hCsym]
  change (∫ x in Set.Icc a b, ∑ k, partialD (W k) k x) = 0
  rw [integral_finset_sum _ (fun k _ => (continuous_partialD _ (hW k) k).integrableOn_Icc)]
  apply Finset.sum_eq_zero
  intro k _
  exact box_partial_integral_zero a b hab (W k) (hW k) k (hboundary k)

end TongWorld
