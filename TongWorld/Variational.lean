import Mathlib

/-! # Finite Gibbs variational principle
The index type is the admissible support: reference weights are strictly positive,
while candidate probabilities may vanish. Thus no infinity-valued logarithms are
silently replaced by finite energies. Logarithms and entropy are in nats. -/
namespace TongWorld
open scoped BigOperators

noncomputable def finiteKL {I : Type*} [Fintype I] (q p : I → ℝ) : ℝ :=
  ∑ i, q i * (Real.log (q i) - Real.log (p i))

/-- The scalar supporting-line inequality, including zero candidate mass. -/
theorem kl_term_lower_bound (q p : ℝ) (hq : 0 ≤ q) (hp : 0 < p) :
    q - p ≤ q * (Real.log q - Real.log p) := by
  rcases eq_or_lt_of_le hq with hq | hq
  · subst q
    simp only [zero_sub, Real.log_zero, zero_mul]
    linarith
  · have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp hq)) hq.le
    rw [Real.log_div hp.ne' hq.ne'] at h
    have hd : q * (p / q - 1) = p - q := by field_simp [hq.ne']
    rw [hd] at h
    nlinarith

/-- Equality is strict away from the reference mass, even at q = 0. -/
theorem kl_term_strict (q p : ℝ) (hq : 0 ≤ q) (hp : 0 < p) (hne : q ≠ p) :
    q - p < q * (Real.log q - Real.log p) := by
  rcases eq_or_lt_of_le hq with hq | hq
  · subst q
    simp only [zero_sub, Real.log_zero, zero_mul]
    linarith
  · have hr : p / q ≠ 1 := by
      intro h
      have := (div_eq_one_iff_eq hq.ne').mp h
      exact hne this.symm
    have h := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos hp hq) hr) hq
    rw [Real.log_div hp.ne' hq.ne'] at h
    have hd : q * (p / q - 1) = p - q := by field_simp [hq.ne']
    rw [hd] at h
    nlinarith

theorem finiteKL_nonneg {I : Type*} [Fintype I] (q p : I → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hqsum : ∑ i, q i = 1) (hpsum : ∑ i, p i = 1) :
    0 ≤ finiteKL q p := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => kl_term_lower_bound (q i) (p i) (hq i) (hp i))
  simpa [finiteKL, Finset.sum_sub_distrib, hqsum, hpsum] using h

theorem finiteKL_pos_of_ne {I : Type*} [Fintype I] (q p : I → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hqsum : ∑ i, q i = 1) (hpsum : ∑ i, p i = 1) (hne : q ≠ p) :
    0 < finiteKL q p := by
  classical
  have hex : ∃ i, q i ≠ p i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨j, hj⟩ := hex
  have h := Finset.sum_lt_sum
    (s := Finset.univ)
    (fun i _ => kl_term_lower_bound (q i) (p i) (hq i) (hp i))
    ⟨j, Finset.mem_univ j, kl_term_strict (q j) (p j) (hq j) (hp j) hj⟩
  simpa [finiteKL, Finset.sum_sub_distrib, hqsum, hpsum] using h

theorem finiteKL_eq_zero_iff {I : Type*} [Fintype I] (q p : I → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hqsum : ∑ i, q i = 1) (hpsum : ∑ i, p i = 1) :
    finiteKL q p = 0 ↔ q = p := by
  constructor
  · intro h
    by_contra hne
    have := finiteKL_pos_of_ne q p hq hp hqsum hpsum hne
    linarith
  · rintro rfl
    simp [finiteKL]

noncomputable def finitePartition {I : Type*} [Fintype I] (w : I → ℝ) : ℝ := ∑ i, w i
noncomputable def gibbsLaw {I : Type*} [Fintype I] (w : I → ℝ) (i : I) : ℝ :=
  w i / finitePartition w
noncomputable def freeEnergy {I : Type*} [Fintype I] (w q : I → ℝ) : ℝ :=
  (∑ i, q i * (-Real.log (w i))) + ∑ i, q i * Real.log (q i)

theorem finitePartition_pos {I : Type*} [Fintype I] [Nonempty I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) : 0 < finitePartition w := by
  exact Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty

theorem gibbsLaw_pos {I : Type*} [Fintype I] [Nonempty I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (i : I) : 0 < gibbsLaw w i :=
  div_pos (hw i) (finitePartition_pos w hw)

theorem gibbsLaw_sum {I : Type*} [Fintype I] [Nonempty I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) : ∑ i, gibbsLaw w i = 1 := by
  simp only [gibbsLaw, ← Finset.sum_div]
  exact div_self (finitePartition_pos w hw).ne'

/-- The variational identity requires only normalization of q; nonnegativity is
needed for its minimization consequence, not for this algebraic identity. -/
theorem gibbs_variational_identity {I : Type*} [Fintype I] [Nonempty I]
    (w q : I → ℝ) (hw : ∀ i, 0 < w i) (hqsum : ∑ i, q i = 1) :
    freeEnergy w q = finiteKL q (gibbsLaw w) - Real.log (finitePartition w) := by
  have hlog (i : I) : Real.log (gibbsLaw w i) =
      Real.log (w i) - Real.log (finitePartition w) :=
    Real.log_div (hw i).ne' (finitePartition_pos w hw).ne'
  unfold freeEnergy finiteKL
  simp_rw [hlog, mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
  rw [← Finset.sum_mul, hqsum, one_mul]
  ring

/-- The minimum value is -log Z and it is attained at the Gibbs distribution. -/
theorem gibbs_minimum_value {I : Type*} [Fintype I] [Nonempty I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    freeEnergy w (gibbsLaw w) = -Real.log (finitePartition w) := by
  rw [gibbs_variational_identity w (gibbsLaw w) hw (gibbsLaw_sum w hw)]
  simp [finiteKL]

/-- Global minimization and its exact equality case on the entire probability
simplex, including boundary distributions with zero entries. -/
theorem gibbs_unique_minimizer {I : Type*} [Fintype I] [Nonempty I]
    (w q : I → ℝ) (hw : ∀ i, 0 < w i)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) :
    freeEnergy w (gibbsLaw w) ≤ freeEnergy w q ∧
      (freeEnergy w q = freeEnergy w (gibbsLaw w) ↔ q = gibbsLaw w) := by
  rw [gibbs_minimum_value w hw, gibbs_variational_identity w q hw hqsum]
  have hnonneg := finiteKL_nonneg q (gibbsLaw w) hq
    (gibbsLaw_pos w hw) hqsum (gibbsLaw_sum w hw)
  have heq := finiteKL_eq_zero_iff q (gibbsLaw w) hq
    (gibbsLaw_pos w hw) hqsum (gibbsLaw_sum w hw)
  constructor
  · linarith
  · constructor
    · intro h
      apply heq.mp
      linarith
    · intro h
      rw [heq.mpr h]
      ring

noncomputable def finiteEntropy {I : Type*} [Fintype I] (q : I → ℝ) : ℝ :=
  -(∑ i, q i * Real.log (q i))

/-- The entropy deficit from the uniform law is exactly a relative entropy. -/
theorem entropy_uniform_gap {I : Type*} [Fintype I] [Nonempty I]
    (q : I → ℝ) (hqsum : ∑ i, q i = 1) :
    finiteKL q (gibbsLaw (fun _ : I => (1 : ℝ))) =
      Real.log (Fintype.card I) - finiteEntropy q := by
  have h := gibbs_variational_identity (fun _ : I => (1 : ℝ)) q
    (by intro _; norm_num) hqsum
  simp [freeEnergy, finitePartition, finiteEntropy] at h ⊢
  linarith

/-- Unique maximum-entropy law, including probability-simplex boundary points. -/
theorem entropy_le_log_card {I : Type*} [Fintype I] [Nonempty I]
    (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) :
    finiteEntropy q ≤ Real.log (Fintype.card I) ∧
      (finiteEntropy q = Real.log (Fintype.card I) ↔
        q = gibbsLaw (fun _ : I => (1 : ℝ))) := by
  have hw : ∀ _ : I, 0 < (1 : ℝ) := by intro _; norm_num
  have hn := finiteKL_nonneg q (gibbsLaw (fun _ : I => (1 : ℝ))) hq
    (gibbsLaw_pos _ hw) hqsum (gibbsLaw_sum _ hw)
  have he := finiteKL_eq_zero_iff q (gibbsLaw (fun _ : I => (1 : ℝ))) hq
    (gibbsLaw_pos _ hw) hqsum (gibbsLaw_sum _ hw)
  rw [entropy_uniform_gap q hqsum] at hn he
  constructor
  · linarith
  · constructor
    · intro h
      apply he.mp
      linarith
    · intro h
      have := he.mpr h
      linarith

end TongWorld
