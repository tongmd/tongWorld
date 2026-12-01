import TongWorld.ClassicalFields
import TongWorld.FisherFields

/-! # Ricci first variation for actual continuous-space connections

Connection components are differentiable functions, and Ricci curvature is
defined from their actual partial derivatives. -/
namespace TongWorld
open scoped BigOperators

noncomputable def connectionRicci {n : ℕ}
    (Γ : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ k, (partialD (Γ k i j) k x - partialD (Γ k i k) j x +
    ∑ l, (Γ k k l x * Γ l i j x - Γ k j l x * Γ l i k x))

noncomputable def ricciLinearVariation {n : ℕ}
    (Γ C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ k, (partialD (C k i j) k x - partialD (C k i k) j x +
    ∑ l, ((C k k l x * Γ l i j x + Γ k k l x * C l i j x) -
      (C k j l x * Γ l i k x + Γ k j l x * C l i k x)))

/-- Actual directional derivative of the Ricci tensor, obtained by
perturbing a differentiable connection field. -/
theorem connectionRicci_hasDerivAt {n : ℕ}
    (Γ C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hΓ : ∀ a b c, Differentiable ℝ (Γ a b c))
    (hC : ∀ a b c, Differentiable ℝ (C a b c))
    (i j : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun ε : ℝ => connectionRicci
      (fun a b c y => Γ a b c y + ε * C a b c y) i j x)
      (ricciLinearVariation Γ C i j x) 0 := by
  have ha (a b : ℝ) : HasDerivAt (fun ε : ℝ => a + ε * b) b 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).mul_const b)
  have hd := HasDerivAt.sum (u := Finset.univ) (fun k _ =>
    ((ha (partialD (Γ k i j) k x) (partialD (C k i j) k x)).sub
      (ha (partialD (Γ k i k) j x) (partialD (C k i k) j x))).add
      (HasDerivAt.sum (u := Finset.univ) (fun l _ =>
        ((ha (Γ k k l x) (C k k l x)).mul (ha (Γ l i j x) (C l i j x))).sub
          ((ha (Γ k j l x) (C k j l x)).mul (ha (Γ l i k x) (C l i k x))))))
  unfold connectionRicci
  simp_rw [partialD_add_const_mul _ _ (hΓ _ _ _) (hC _ _ _)]
  simpa only [ricciLinearVariation, zero_mul, add_zero] using hd

noncomputable def connectionCovariantDerivative {n : ℕ}
    (Γ C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (k a b c : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialD (C a b c) k x + ∑ l,
    (Γ a k l x * C l b c x - Γ l k b x * C a l c x - Γ l k c x * C a b l x)

/-- The Palatini identity in coordinates for torsion-free connections and
symmetric connection perturbations. -/
theorem ricci_variation_eq_covariant_divergence {n : ℕ}
    (Γ C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hΓ : ∀ a b c x, Γ a b c x = Γ a c b x)
    (hC : ∀ a b c x, C a b c x = C a c b x)
    (i j : Fin n) (x : Fin n → ℝ) :
    ricciLinearVariation Γ C i j x =
      ∑ k, (connectionCovariantDerivative Γ C k k i j x -
        connectionCovariantDerivative Γ C j k i k x) := by
  have h₁ : (∑ k, ∑ l, C k k l x * Γ l i j x) =
      ∑ k, ∑ l, Γ l j i x * C k l k x := by
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [hC k k l x, hΓ l i j x]
    ring
  have h₂ : (∑ k, ∑ l, C k j l x * Γ l i k x) =
      ∑ k, ∑ l, Γ l k i x * C k l j x := by
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [hC k j l x, hΓ l i k x]
    ring
  have h₃ : (∑ k, ∑ l, Γ l k j x * C k i l x) =
      ∑ k, ∑ l, Γ l j k x * C k i l x := by
    simp_rw [hΓ _ _ j x]
  unfold ricciLinearVariation connectionCovariantDerivative
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h₁, h₂, h₃]
  ring

end TongWorld
