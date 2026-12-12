import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace TongWorld

/-- A single deterministic `S_n`-invariant, symmetric, nonnegative, zero-diagonal site affinity matrix on `Fin n`.
    Note (v4 audit): applies strictly to a deterministic matrix fixed by every permutation (`W (π i) (π j) = W i j`),
    NOT to an exchangeable random matrix distribution (see `ObserverWorldConstraints.permConj_preserves_eigenvector`). -/
structure ExchangeableAffinity (n : ℕ) where
  W : Fin n → Fin n → ℝ
  diag_zero : ∀ i, W i i = 0
  symm : ∀ i j, W i j = W j i
  nonneg : ∀ i j, 0 ≤ W i j
  equivariant : ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n), W (π i) (π j) = W i j

/-- Any `S_n`-equivariant zero-diagonal affinity matrix is constant off the diagonal. -/
theorem exchangeable_affinity_eq_const_offDiag {n : ℕ} (hn : 2 ≤ n)
    (A : ExchangeableAffinity n) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ i j : Fin n, A.W i j = if i = j then 0 else a := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨1, by omega⟩
  have hne₀ : i₀ ≠ j₀ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, j₀] at this
  refine ⟨A.W i₀ j₀, A.nonneg i₀ j₀, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst hij
    simp [A.diag_zero]
  · simp only [hij, ↓reduceIte]
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
    let j₁ : Fin n := σ₁ j₀
    have hj₁_ne : j₁ ≠ i := by
      intro h
      have h1 : σ₁ j₀ = σ₁ i₀ := by
        simpa [j₁, σ₁] using h
      exact hne₀.symm (σ₁.injective h1)
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap j₁ j
    let π : Equiv.Perm (Fin n) := σ₂ * σ₁
    have hπi : π i₀ = i := by
      have h1 : σ₁ i₀ = i := Equiv.swap_apply_left i₀ i
      have h2 : σ₂ i = i := Equiv.swap_apply_of_ne_of_ne hj₁_ne.symm hij
      simp [π, h1, h2]
    have hπj : π j₀ = j := by
      have h1 : σ₁ j₀ = j₁ := rfl
      have h2 : σ₂ j₁ = j := Equiv.swap_apply_left j₁ j
      simp [π, h1, h2]
    have hEq := A.equivariant π i₀ j₀
    rw [hπi, hπj] at hEq
    exact hEq

/-- Normalized graph Laplacian action `(L_norm f) i = f i - (1 / (n - 1)) ∑_{j ≠ i} f j`. -/
noncomputable def completeNormalizedLaplacian {n : ℕ} (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  f i - (1 / ((n : ℝ) - 1)) * ∑ j : Fin n, (if i = j then (0 : ℝ) else 1) * f j

/-- Degree of every vertex in an `S_n`-equivariant affinity matrix with off-diagonal weight `a`. -/
theorem exchangeable_degree_eq {n : ℕ} (a : ℝ) (i : Fin n) :
    (∑ j : Fin n, if i = j then (0 : ℝ) else a) = a * ((n : ℝ) - 1) := by
  have hsum : (∑ j : Fin n, if i = j then (0 : ℝ) else a) =
      (∑ j : Fin n, a) - a := by
    have hsplit : (∑ j : Fin n, a) =
        (∑ j : Fin n, if i = j then a else 0) + (∑ j : Fin n, if i = j then (0 : ℝ) else a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hdiag : (∑ j : Fin n, if i = j then a else 0) = a := by
      simp
    linarith
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For any nonzero `S_n`-equivariant affinity matrix, the normalized Laplacian is independent
of the coupling scale `a > 0` and equals `completeNormalizedLaplacian`. -/
theorem exchangeable_normalizedLaplacian_eq_complete {n : ℕ} (hn : 2 ≤ n)
    (A : ExchangeableAffinity n) (a : ℝ) (ha : 0 < a)
    (hW : ∀ i j : Fin n, A.W i j = if i = j then 0 else a)
    (f : Fin n → ℝ) (i : Fin n) :
    f i - (1 / (∑ j : Fin n, A.W i j)) * ∑ j : Fin n, A.W i j * f j =
      completeNormalizedLaplacian f i := by
  have hdeg : (∑ j : Fin n, A.W i j) = a * ((n : ℝ) - 1) := by
    simpa [hW] using exchangeable_degree_eq a i
  have hnum : (∑ j : Fin n, A.W i j * f j) =
      a * ∑ j : Fin n, (if i = j then (0 : ℝ) else 1) * f j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hW i j]
    split_ifs <;> ring
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hdeg, hnum, completeNormalizedLaplacian]
  have ha0 : a ≠ 0 := ne_of_gt ha
  field_simp [ha0, hn1]
  ring

/-- The constant vector `1` lies in the kernel of `completeNormalizedLaplacian`. -/
theorem completeNormalizedLaplacian_ones_eq_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    completeNormalizedLaplacian (fun _ : Fin n => (1 : ℝ)) i = 0 := by
  unfold completeNormalizedLaplacian
  have hsum : (∑ j : Fin n, (if i = j then (0 : ℝ) else 1) * 1) = (n : ℝ) - 1 := by
    simpa using exchangeable_degree_eq 1 i
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hsum]
  field_simp [hn1]

/-- Complete spectral collapse: every zero-mean observable `f ⊥ 1` is an exact eigenvector
of `completeNormalizedLaplacian` with the single eigenvalue `n / (n - 1)`. -/
theorem completeNormalizedLaplacian_orth_eq_smul {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → ℝ) (horth : ∑ j : Fin n, f j = 0) (i : Fin n) :
    completeNormalizedLaplacian f i = ((n : ℝ) / ((n : ℝ) - 1)) * f i := by
  unfold completeNormalizedLaplacian
  have hsum : (∑ j : Fin n, (if i = j then (0 : ℝ) else 1) * f j) = - f i := by
    have hsplit : (∑ j : Fin n, f j) =
        (∑ j : Fin n, if i = j then f j else 0) +
        (∑ j : Fin n, (if i = j then (0 : ℝ) else 1) * f j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hdiag : (∑ j : Fin n, if i = j then f j else 0) = f i := by
      simp
    linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hsum]
  field_simp [hn1]
  ring

/-- Collapse of the normalized Dirichlet quadratic form on `1^⊥`:
`⟨f, L_norm f⟩ = (n / (n - 1)) * ‖f‖₂²` for every zero-mean `f`. -/
theorem exchangeable_dirichlet_collapse {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → ℝ) (horth : ∑ j : Fin n, f j = 0) :
    (∑ i : Fin n, f i * completeNormalizedLaplacian f i) =
      ((n : ℝ) / ((n : ℝ) - 1)) * (∑ i : Fin n, (f i) ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [completeNormalizedLaplacian_orth_eq_smul hn f horth i]
  ring

end TongWorld
