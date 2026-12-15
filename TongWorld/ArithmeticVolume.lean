import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The real volume estimate for a rank minor

Apply the arithmetic–geometric mean inequality to the eigenvalues of
the Gram matrix. A minor of an identity matrix is a partial permutation,
so its squared Frobenius norm is bounded by its size, even when the row
and column sets differ.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Matrix Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem prod_le_mean_pow (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) {u : ℝ} (hp : 0 < u)
    (hs : ∑ i, f i ≤ Fintype.card I * u) : ∏ i, f i ≤ u ^ Fintype.card I := by
  have hb : ∑ i, (f i / u - 1) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [sub_nonpos, ← div_eq_mul_inv, div_le_iff₀ hp]
    exact hs
  calc
    _ ≤ ∏ i, u * Real.exp (f i / u - 1) := by
      apply Finset.prod_le_prod (fun i _ => hf i)
      intro i _
      rw [mul_comm, ← div_le_iff₀ hp]
      simpa using Real.add_one_le_exp (f i / u - 1)
    _ = u ^ Fintype.card I * Real.exp (∑ i, (f i / u - 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Real.exp_sum]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hb)

private theorem eig_sum {A : Matrix I I ℝ} (h : A.IsHermitian) :
    ∑ i, h.eigenvalues i = A.trace := by
  have he := congrArg Matrix.trace h.star_mul_self_mul_eq_diagonal
  rw [Matrix.trace_mul_cycle, (Matrix.mem_unitaryGroup_iff).mp h.eigenvectorUnitary.2,
    one_mul, Matrix.trace_diagonal] at he
  simpa using he.symm

theorem det_le_frobenius (B : Matrix I I ℝ) {u : ℝ} (hu : 0 < u)
    (hs : (∑ i, ∑ j, (B i j)^2) ≤ Fintype.card I * u^2) :
    |B.det| ≤ u ^ Fintype.card I := by
  have h := Matrix.posSemidef_self_mul_conjTranspose B
  have ht : (B * Bᴴ).trace = ∑ i, ∑ j, (B i j)^2 := by
    simp [Matrix.trace, Matrix.mul_apply, sq]
  have he := prod_le_mean_pow h.1.eigenvalues h.eigenvalues_nonneg (sq_pos_of_pos hu)
    (by rw [eig_sum, ht]; exact hs)
  have hd : (B * Bᴴ).det = ∏ i, h.1.eigenvalues i := by
    simpa using h.1.det_eq_prod_eigenvalues
  rw [← hd, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, ← sq, ← pow_mul,
    Nat.mul_comm, pow_mul] at he
  have hh : |B.det| ^ 2 ≤ (u ^ Fintype.card I)^2 := by rwa [sq_abs]
  exact le_of_sq_le_sq hh (by positivity)

omit [DecidableEq I] in
private theorem energy_sub (P E : Matrix I I ℝ) {t : ℝ} (ht : 0 < t)
    (hP : ∑ i, ∑ j, (P i j)^2 ≤ (Fintype.card I : ℝ))
    (hE : ∑ i, ∑ j, (E i j)^2 ≤ Fintype.card I * t^2) :
    (∑ i, ∑ j, (P i j - E i j)^2) ≤ Fintype.card I * (1 + t)^2 := by
  have ha (x y : ℝ) : t * (x-y)^2 ≤ (t+t^2) * x^2 + (1+t)*y^2 := by
    nlinarith [sq_nonneg (t*x+y)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => ha (P i j) (E i j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  apply le_of_mul_le_mul_left _ ht
  exact hs.trans ((add_le_add (mul_le_mul_of_nonneg_left hP (by positivity))
    (mul_le_mul_of_nonneg_left hE (by positivity))).trans_eq (by ring))

private theorem embed_sum {J : Type*} [Fintype J] (r : J ↪ I) (f : I → ℝ) (h : ∀ i, 0 ≤ f i) :
    ∑ j, f (r j) ≤ ∑ i, f i := by
  rw [← Finset.sum_image (f := f) r.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => h x

theorem minor_volume {J : Type*} [Fintype J] [DecidableEq J] (r c : J ↪ I)
    (B E : Matrix I I ℝ) (h : B + E = 1) {t : ℝ} (ht : 0 ≤ t)
    (hE : ∑ i, ∑ j, (E i j)^2 ≤ Fintype.card J * t^2) :
    |(B.submatrix r c).det| ≤ (1 + t) ^ Fintype.card J := by
  have hb : B = 1 - E := eq_sub_iff_add_eq.mpr h
  rw [hb]
  let P := (1 : Matrix I I ℝ).submatrix r c
  have hp : ∑ i, ∑ j, (P i j)^2 ≤ (Fintype.card J : ℝ) := by
    have hx : (∑ _i : J, (1 : ℝ)) = Fintype.card J := by simp
    rw [← hx]
    refine Finset.sum_le_sum fun i _ =>
      (embed_sum c (fun k => ((1 : Matrix I I ℝ) (r i) k)^2) (fun _ => sq_nonneg _)).trans ?_
    simp [Matrix.one_apply]
  apply det_le_frobenius _ (by positivity)
  rcases ht.eq_or_lt with h0 | hpos
  · subst t
    have hz : E = 0 := by
      ext i j
      have hh := (Finset.single_le_sum (f := fun k => (E i k)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)).trans ((Finset.single_le_sum (f := fun x => ∑ k, (E x k)^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hE)
      simp at hh
      exact hh
    simpa [hz, P] using hp
  · refine energy_sub P (E.submatrix r c) hpos hp ?_
    refine le_trans ?_ hE
    refine le_trans ?_ (embed_sum r (fun x => ∑ k, (E x k)^2)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact Finset.sum_le_sum fun i _ => embed_sum c (fun k => (E (r i) k)^2) (fun _ => sq_nonneg _)

end
end TongWorld.ArithmeticCuts
