import TongWorld.ExactRetrieval
import TongWorld.TensorEntropy

/-! # Exact retrieval from arbitrary density matrices
The positive eigencomponent used below is selected from each actual density
matrix. Zero-error outcomes survive this selection, so mixed states cannot
evade the Hilbert-dimension lower bound. -/
namespace TongWorld
open scoped BigOperators Matrix ComplexOrder
noncomputable section
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem effect_trace_spectral (A ρ : Matrix D D ℂ) (hρ : ρ.IsHermitian) :
    (A*ρ).trace.re = ∑ k, hρ.eigenvalues k *
      (effectForm A (fun i => hρ.eigenvectorUnitary i k)
        (fun i => hρ.eigenvectorUnitary i k)).re := by
  let U : Matrix D D ℂ := hρ.eigenvectorUnitary
  have hform (k : D) : (star U*A*U) k k = effectForm A (fun i => U i k) (fun i => U i k) := by
    simp only [Matrix.mul_apply,Matrix.star_apply,effectForm,Matrix.mulVec,dotProduct,
      Pi.star_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hs : ρ = U*Matrix.diagonal (fun k => (hρ.eigenvalues k : ℂ))*star U := by
    simpa [U] using hρ.spectral_theorem
  have ht : (A*ρ).trace = (star U*A*U*Matrix.diagonal (fun k => (hρ.eigenvalues k : ℂ))).trace := by
    conv_lhs => rw [hs]
    calc
      _ = ((A*U*Matrix.diagonal (fun k => (hρ.eigenvalues k : ℂ)))*star U).trace := by
        simp only [mul_assoc]
      _ = (star U*(A*U*Matrix.diagonal (fun k => (hρ.eigenvalues k : ℂ)))).trace :=
        Matrix.trace_mul_comm _ _
      _ = _ := by simp only [mul_assoc]
  rw [ht]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,hform,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem spectral_column_unit (ρ : Matrix D D ℂ) (hρ : ρ.IsHermitian) (k : D) :
    dotProduct (star (fun i => hρ.eigenvectorUnitary i k))
      (fun i => hρ.eigenvectorUnitary i k) = 1 := by
  have h := congrArg (fun M : Matrix D D ℂ => M k k)
    (unitary.coe_star_mul_self hρ.eigenvectorUnitary)
  simpa [Matrix.mul_apply,Matrix.star_apply,dotProduct] using h

/-- A positive spectral component of a normalized density matrix reproduces
all its zero-probability positive-effect outcomes. -/
theorem density_pure_zero_component (ρ : Matrix D D ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    ∃ u : D → ℂ, dotProduct (star u) u = 1 ∧
      ∀ A : Matrix D D ℂ, A.PosSemidef → (A*ρ).trace.re = 0 → (effectForm A u u).re = 0 := by
  have hsum : (∑ k, hρ.1.eigenvalues k) = 1 := by
    rw [← hermitian_trace_real_eq_sum_eigenvalues ρ hρ.1,htr]
    rfl
  have hpos : ∃ k, 0 < hρ.1.eigenvalues k := by
    by_contra h
    have hle := Finset.sum_nonpos (s := Finset.univ)
      (fun k _ => le_of_not_gt (not_exists.mp h k))
    linarith
  obtain ⟨k,hk⟩ := hpos
  let u : D → ℂ := fun i => hρ.1.eigenvectorUnitary i k
  refine ⟨u,spectral_column_unit ρ hρ.1 k,?_⟩
  intro A hA hz
  have hnon (j : D) : 0 ≤ (effectForm A
      (fun i => hρ.1.eigenvectorUnitary i j) (fun i => hρ.1.eigenvectorUnitary i j)).re :=
    hA.re_dotProduct_nonneg _
  have hw (j : D) : 0 ≤ hρ.1.eigenvalues j := hρ.eigenvalues_nonneg j
  rw [effect_trace_spectral A ρ hρ.1] at hz
  have hle := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hw j) (hnon j))
    (Finset.mem_univ k)
  rw [hz] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle hk) (hnon k)

/-- The exact-bit retrieval dimension bound holds for arbitrary PSD trace-one
encoding matrices, including mixed states and zero eigenvalues. -/
theorem exact_mixed_quantum_memory_bound (n : ℕ)
    (ρ : (Fin n → Bool) → Matrix D D ℂ) (E : Fin n → Bool → Matrix D D ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef) (htr : ∀ x, (ρ x).trace = 1)
    (hpos : ∀ i b, (E i b).PosSemidef) (hsum : ∀ i, ∑ b, E i b = 1)
    (hexact : ∀ x i b, ((E i b)*(ρ x)).trace.re = if x i = b then 1 else 0) :
    2^n ≤ Fintype.card D := by
  classical
  choose ψ hunit hzero using fun x => density_pure_zero_component (ρ x) (hρ x) (htr x)
  apply exact_quantum_memory_bound n ψ E hunit hpos hsum
  intro x i b
  have hwrong (c : Bool) (hc : x i ≠ c) : (effectForm (E i c) (ψ x) (ψ x)).re = 0 :=
    hzero x (E i c) (hpos i c) (by rw [hexact,if_neg hc])
  by_cases hb : x i = b
  · rw [if_pos hb]
    have hp := (povm_probabilities (E i) (hpos i) (hsum i) (ψ x) (hunit x)).2
    have he (c : Bool) : (effectForm (E i c) (ψ x) (ψ x)).re =
        if c=b then (effectForm (E i b) (ψ x) (ψ x)).re else 0 := by
      by_cases hc : c=b
      · subst c; simp
      · rw [if_neg hc]
        exact hwrong c (fun h => hc (h.symm.trans hb))
    have hreduce : (∑ c : Bool, (effectForm (E i c) (ψ x) (ψ x)).re) =
        (effectForm (E i b) (ψ x) (ψ x)).re := by
      calc
        _ = ∑ c : Bool, if c=b then (effectForm (E i b) (ψ x) (ψ x)).re else 0 :=
          Finset.sum_congr rfl (fun c _ => he c)
        _ = _ := by simp
    rw [hreduce] at hp
    exact hp
  · rw [if_neg hb]
    exact hwrong b hb

end
end TongWorld
