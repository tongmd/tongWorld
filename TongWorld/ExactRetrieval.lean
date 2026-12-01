import TongWorld.POVMBounds

/-! # The dimension cost of exact retrieval
Each requested bit may use a different binary POVM. Perfect retrieval of every
bit still forces all complete input words to have mutually orthogonal states. -/
namespace TongWorld
open scoped BigOperators InnerProductSpace ComplexOrder

/-- Any classical encoding with an exact decoder is injective and needs at
least as many memory states as possible input words. -/
theorem exact_classical_memory_bound (n : ℕ) {M : Type*} [Fintype M]
    (encode : (Fin n → Bool) → M) (decode : M → (Fin n → Bool))
    (hexact : ∀ x, decode (encode x) = x) : 2^n ≤ Fintype.card M := by
  have hinj : Function.Injective encode := Function.LeftInverse.injective hexact
  simpa using Fintype.card_le_of_injective encode hinj

/-- Bitwise exact quantum retrieval forces a pairwise-orthogonal family even
when the decoding measurement is allowed to depend on the requested bit. -/
theorem exact_quantum_retrieval_orthogonal (n : ℕ) {D : Type*}
    [Fintype D] [DecidableEq D]
    (ψ : (Fin n → Bool) → D → ℂ) (E : Fin n → Bool → Matrix D D ℂ)
    (hpos : ∀ i b, (E i b).PosSemidef) (hsum : ∀ i, ∑ b, E i b = 1)
    (hexact : ∀ x i b, (effectForm (E i b) (ψ x) (ψ x)).re = if x i = b then 1 else 0)
    {x y : Fin n → Bool} (hxy : x ≠ y) : dotProduct (star (ψ x)) (ψ y) = 0 := by
  classical
  have hi : ∃ i, x i ≠ y i := by
    by_contra h
    apply hxy
    funext i
    exact not_ne_iff.mp (not_exists.mp h i)
  obtain ⟨i,hi⟩ := hi
  have h := povm_overlap_bound (E i) (hpos i) (hsum i) (ψ x) (ψ y)
  have hz (b : Bool) : Real.sqrt
      ((effectForm (E i b) (ψ x) (ψ x)).re * (effectForm (E i b) (ψ y) (ψ y)).re) = 0 := by
    rw [hexact, hexact]
    by_cases hx : x i = b
    · have hy : y i ≠ b := fun hy => hi (hx.trans hy.symm)
      simp [hx,hy]
    · simp [hx]
  simp_rw [hz] at h
  simp only [Finset.sum_const_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- Storing every n-bit word for exact requested-bit retrieval needs Hilbert
space dimension at least 2^n. This is a dimension statement, not an entropy
claim about approximate predictive tasks. -/
theorem exact_quantum_memory_bound (n : ℕ) {D : Type*}
    [Fintype D] [DecidableEq D]
    (ψ : (Fin n → Bool) → D → ℂ) (E : Fin n → Bool → Matrix D D ℂ)
    (hunit : ∀ x, dotProduct (star (ψ x)) (ψ x) = 1)
    (hpos : ∀ i b, (E i b).PosSemidef) (hsum : ∀ i, ∑ b, E i b = 1)
    (hexact : ∀ x i b, (effectForm (E i b) (ψ x) (ψ x)).re = if x i = b then 1 else 0) :
    2^n ≤ Fintype.card D := by
  classical
  let v : (Fin n → Bool) → EuclideanSpace ℂ D := fun x =>
    (WithLp.equiv 2 (D → ℂ)).symm (ψ x)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro x y
    change dotProduct (ψ y) (star (ψ x)) = _
    rw [dotProduct_comm]
    by_cases h : x=y
    · subst y
      simp [hunit]
    · rw [if_neg h]
      exact exact_quantum_retrieval_orthogonal n ψ E hpos hsum hexact h
  simpa using hv.linearIndependent.fintype_card_le_finrank

end TongWorld
