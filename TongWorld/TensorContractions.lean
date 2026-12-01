import TongWorld.MetricCompatibility
import TongWorld.PalatiniVariation

/-! # Covariant differentiation of actual tensor contractions -/
namespace TongWorld
open scoped BigOperators

theorem partialD_sum {n : ℕ} {I : Type*} [Fintype I]
    (f : I → (Fin n → ℝ) → ℝ) (hf : ∀ i, Differentiable ℝ (f i))
    (k : Fin n) (x : Fin n → ℝ) :
    partialD (fun y => ∑ i, f i y) k x = ∑ i, partialD (f i) k x := by
  have hd := (HasFDerivAt.sum (u := Finset.univ) (fun i _ => (hf i x).hasFDerivAt)).fderiv
  unfold partialD
  rw [hd]
  simp

noncomputable def tensorConnectionTrace {n : ℕ}
    (C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) : ℝ := ∑ j, C j i j x

noncomputable def covariantCovectorDerivative {n : ℕ}
    (Γ : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (T : Fin n → (Fin n → ℝ) → ℝ) (k i : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialD (T i) k x - ∑ l, Γ l k i x * T l x

noncomputable def covariantVectorDerivative {n : ℕ}
    (Γ : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (V : Fin n → (Fin n → ℝ) → ℝ) (k a : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialD (V a) k x + ∑ l, Γ a k l x * V l x

/-- Covariant differentiation commutes with the upper/lower contraction of
a genuine differentiable (1,2) tensor field. -/
theorem covariant_connection_trace {n : ℕ}
    (Γ C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hC : ∀ a b c, Differentiable ℝ (C a b c)) (k i : Fin n) (x : Fin n → ℝ) :
    covariantCovectorDerivative Γ (tensorConnectionTrace C) k i x =
      ∑ j, connectionCovariantDerivative Γ C k j i j x := by
  have hswap : (∑ j, ∑ l, Γ j k l x * C l i j x) =
      ∑ j, ∑ l, Γ l k j x * C j i l x := by rw [Finset.sum_comm]
  have hmul : (∑ l, Γ l k i x * ∑ j, C j l j x) =
      ∑ j, ∑ l, Γ l k i x * C j l j x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  unfold covariantCovectorDerivative tensorConnectionTrace connectionCovariantDerivative
  rw [partialD_sum _ (fun j => hC j i j)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hswap, hmul]
  ring

noncomputable def raiseCovector {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin n → (Fin n → ℝ) → ℝ) (a : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, q x a i * T i x

/-- Raising an index commutes with covariant differentiation whenever the
inverse-metric compatibility identity holds for the actual coordinate
partials. This compatibility is derived for the Levi–Civita metric in
`inverse_metric_compatible_matrix`. -/
theorem covariant_raise_covector {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Γ : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (T : Fin n → (Fin n → ℝ) → ℝ)
    (hq : ∀ a b, Differentiable ℝ (fun y => q y a b))
    (hT : ∀ a, Differentiable ℝ (T a))
    (hcompat : ∀ k a b x, partialD (fun y => q y a b) k x =
      -((∑ l, Γ a k l x * q x l b) + (∑ l, Γ b k l x * q x a l)))
    (k a : Fin n) (x : Fin n → ℝ) :
    covariantVectorDerivative Γ (raiseCovector q T) k a x =
      ∑ i, q x a i * covariantCovectorDerivative Γ T k i x := by
  have h₁ : (∑ i, ∑ l, T i x * (Γ a k l x * q x l i)) =
      ∑ l, ∑ i, Γ a k l x * (q x l i * T i x) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h₂ : (∑ i, ∑ l, T i x * (Γ i k l x * q x a l)) =
      ∑ i, ∑ l, q x a i * (Γ l k i x * T l x) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    ring
  unfold covariantVectorDerivative raiseCovector covariantCovectorDerivative
  rw [partialD_sum _ (fun i => (hq a i).mul (hT i))]
  simp_rw [partialD_mul _ _ (hq a _) (hT _), hcompat]
  simp only [mul_neg, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [h₁, h₂]
  ring

private theorem sum_swap_first_third {I : Type*} [Fintype I] (f : I → I → I → ℝ) :
    (∑ i, ∑ j, ∑ l, f i j l) = ∑ i, ∑ j, ∑ l, f l j i := by
  calc
    _ = ∑ i, ∑ l, ∑ j, f i j l := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, f i j l := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_comm

noncomputable def contractConnectionTensor {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (a : Fin n) (x : Fin n → ℝ) : ℝ := ∑ i, ∑ j, q x i j * C a i j x

/-- Metric-compatible contraction of both lower indices of an actual
(1,2) tensor commutes with covariant differentiation. -/
theorem covariant_contract_connection_tensor {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Γ C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hq : ∀ a b, Differentiable ℝ (fun y => q y a b))
    (hC : ∀ a b c, Differentiable ℝ (C a b c))
    (hcompat : ∀ k a b x, partialD (fun y => q y a b) k x =
      -((∑ l, Γ a k l x * q x l b) + (∑ l, Γ b k l x * q x a l)))
    (k a : Fin n) (x : Fin n → ℝ) :
    covariantVectorDerivative Γ (contractConnectionTensor q C) k a x =
      ∑ i, ∑ j, q x i j * connectionCovariantDerivative Γ C k a i j x := by
  have hu : (∑ l, ∑ i, ∑ j, Γ a k l x * (q x i j * C l i j x)) =
      ∑ i, ∑ j, ∑ l, q x i j * (Γ a k l x * C l i j x) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have h₁ : (∑ i, ∑ j, ∑ l, C a i j x * (Γ i k l x * q x l j)) =
      ∑ i, ∑ j, ∑ l, q x i j * (Γ l k i x * C a l j x) := by
    rw [sum_swap_first_third]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have h₂ : (∑ i, ∑ j, ∑ l, C a i j x * (Γ j k l x * q x i l)) =
      ∑ i, ∑ j, ∑ l, q x i j * (Γ l k j x * C a i l x) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  unfold covariantVectorDerivative contractConnectionTensor connectionCovariantDerivative
  rw [partialD_sum _ (fun i => Differentiable.sum (fun j _ => (hq i j).mul (hC a i j)))]
  simp_rw [partialD_sum _ (fun j => (hq _ j).mul (hC a _ j))]
  simp_rw [partialD_mul _ _ (hq _ _) (hC a _ _), hcompat]
  simp only [mul_neg, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hu, h₁, h₂]
  ring

noncomputable def palatiniVector {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (a : Fin n) (x : Fin n → ℝ) : ℝ :=
  contractConnectionTensor q C a x - raiseCovector q (tensorConnectionTrace C) a x

theorem covariantVectorDerivative_sub {n : ℕ}
    (Γ : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (U V : Fin n → (Fin n → ℝ) → ℝ)
    (hU : ∀ a, Differentiable ℝ (U a)) (hV : ∀ a, Differentiable ℝ (V a))
    (k a : Fin n) (x : Fin n → ℝ) :
    covariantVectorDerivative Γ (fun a y => U a y - V a y) k a x =
      covariantVectorDerivative Γ U k a x - covariantVectorDerivative Γ V k a x := by
  unfold covariantVectorDerivative
  rw [partialD_sub _ _ (hU a) (hV a)]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The contracted Palatini identity is the covariant divergence of an
explicit vector, obtained by differentiating actual tensor contractions. -/
theorem contractedRicci_covariantDivergence {n : ℕ}
    (q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Γ C : Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hq : ∀ a b, Differentiable ℝ (fun y => q y a b))
    (hC : ∀ a b c, Differentiable ℝ (C a b c))
    (hcompat : ∀ k a b x, partialD (fun y => q y a b) k x =
      -((∑ l, Γ a k l x * q x l b) + (∑ l, Γ b k l x * q x a l)))
    (hqsym : ∀ x a b, q x a b = q x b a)
    (hΓsym : ∀ a b c x, Γ a b c x = Γ a c b x)
    (hCsym : ∀ a b c x, C a b c x = C a c b x)
    (x : Fin n → ℝ) :
    (∑ i, ∑ j, q x i j * ricciLinearVariation Γ C i j x) =
      ∑ k, covariantVectorDerivative Γ (palatiniVector q C) k k x := by
  have hU (a : Fin n) : Differentiable ℝ (contractConnectionTensor q C a) :=
    Differentiable.sum (fun i _ => Differentiable.sum (fun j _ => (hq i j).mul (hC a i j)))
  have hT (a : Fin n) : Differentiable ℝ (tensorConnectionTrace C a) :=
    Differentiable.sum (fun j _ => hC j a j)
  have hV (a : Fin n) : Differentiable ℝ (raiseCovector q (tensorConnectionTrace C) a) :=
    Differentiable.sum (fun i _ => (hq a i).mul (hT i))
  have h₁ : (∑ k, ∑ i, ∑ j, q x i j * connectionCovariantDerivative Γ C k k i j x) =
      ∑ i, ∑ j, ∑ k, q x i j * connectionCovariantDerivative Γ C k k i j x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  have h₂ : (∑ k, ∑ i, ∑ j, q x k i * connectionCovariantDerivative Γ C k j i j x) =
      ∑ i, ∑ j, ∑ k, q x i j * connectionCovariantDerivative Γ C j k i k x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [hqsym x j i]
  change _ = ∑ k, covariantVectorDerivative Γ
    (fun a y => contractConnectionTensor q C a y - raiseCovector q (tensorConnectionTrace C) a y) k k x
  simp_rw [covariantVectorDerivative_sub Γ _ _ hU hV,
    covariant_contract_connection_tensor q Γ C hq hC hcompat,
    covariant_raise_covector q Γ _ hq hT hcompat,
    covariant_connection_trace Γ C hC,
    ricci_variation_eq_covariant_divergence Γ C hΓsym hCsym]
  simp only [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  rw [h₁, h₂]

end TongWorld

