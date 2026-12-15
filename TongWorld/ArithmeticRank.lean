import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Rank retained by an identity block with squared error

An error equal to the identity on a kernel must spend at least one unit
of squared Frobenius norm per kernel direction. Selecting independent
rows and then independent columns gives a nonzero minor of the surviving rank.
-/

namespace TongWorld.ArithmeticCuts

open Matrix Module
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {I : Type*} [Fintype I]

private theorem euclidean_norm_sq (y : EuclideanSpace ℝ I) :
    ‖y‖ ^ 2 = ∑ j, y j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Apply Bessel's inequality to each row of E and sum over the rows. -/
private theorem fixed_orthonormal_bound [DecidableEq I] (E : Matrix I I ℝ)
    {d : ℕ} (v : Fin d → EuclideanSpace ℝ I) (hv : Orthonormal ℝ v)
    (hfix : ∀ j, toEuclideanLin E (v j) = v j) :
    (d : ℝ) ≤ ∑ i, ∑ k, (E i k) ^ 2 := by
  have hrow (i : I) : ∑ j, (v j i) ^ 2 ≤ ∑ k, (E i k) ^ 2 := by
    let x : EuclideanSpace ℝ I := (WithLp.equiv 2 (I → ℝ)).symm (E i)
    have hi (j : Fin d) : ⟪v j, x⟫ = v j i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (toEuclideanLin E (v j)) i = v j i
      rw [hfix]
    have h := hv.sum_inner_products_le (s := Finset.univ) x
    simp only [hi, Real.norm_eq_abs, sq_abs, euclidean_norm_sq] at h
    exact h
  have hcol (j : Fin d) : ∑ i, v j i ^ 2 = 1 := by
    rw [← euclidean_norm_sq, hv.1 j, one_pow]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  rw [Finset.sum_comm] at ht
  simpa only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using ht

/-- Rank-nullity and the exact identity action of E on ker B give a bound
without any assumption on the entries or on the size of the error. -/
theorem card_le_rank_add_error_sq [DecidableEq I] (B E : Matrix I I ℝ)
    (h : B + E = 1) :
    (Fintype.card I : ℝ) ≤ (B.rank : ℝ) + ∑ i, ∑ j, (E i j) ^ 2 := by
  let K := LinearMap.ker (toEuclideanLin B)
  let b := stdOrthonormalBasis ℝ K
  let v : Fin (finrank ℝ K) → EuclideanSpace ℝ I := fun j => b j
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hfix (j) : toEuclideanLin E (v j) = v j := by
    have hz : toEuclideanLin B (v j) = 0 := (b j).property
    have h1 : toEuclideanLin (1 : Matrix I I ℝ) (v j) = v j := by
      rw [toEuclideanLin_apply, one_mulVec]
      rfl
    rw [← h, map_add, LinearMap.add_apply, hz, zero_add] at h1
    exact h1
  have hdim : B.rank + finrank ℝ K = Fintype.card I := by
    rw [B.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun I ℝ).toBasis
      (EuclideanSpace.basisFun I ℝ).toBasis]
    exact (toEuclideanLin B).finrank_range_add_finrank_ker.trans (by simp)
  rw [← hdim, Nat.cast_add]
  exact add_le_add_left (fixed_orthonormal_bound E v hv hfix) _

private theorem select_rows {J : Type*} [Fintype J] (B : Matrix I J ℝ)
    {s : ℕ} (hs : B.rank = s) :
    ∃ r : Fin s ↪ I, LinearIndependent ℝ (B.row ∘ r) := by
  obtain ⟨L, j, hj, hspan, hli⟩ := exists_linearIndependent' ℝ B.row
  letI : Fintype L := Fintype.ofInjective j hj
  have hsize : Fintype.card L = s := by
    rw [← hs, B.rank_eq_finrank_span_row, ← hspan]
    exact (finrank_span_eq_card hli).symm
  let e := (Fintype.equivFinOfCardEq hsize).symm
  exact ⟨⟨j ∘ e, hj.comp e.injective⟩, hli.comp e e.injective⟩

/-- A nonzero square minor of size rank B, including the rank-zero case. -/
theorem exists_rank_minor (B : Matrix I I ℝ) :
    ∃ r c : Fin B.rank ↪ I, (B.submatrix r c).det ≠ 0 := by
  obtain ⟨r, hr⟩ := select_rows B rfl
  let A := B.submatrix r id
  have hA : LinearIndependent ℝ A.row := hr
  have hs : Aᵀ.rank = B.rank := by rw [rank_transpose, hA.rank_matrix, Fintype.card_fin]
  obtain ⟨c, hc⟩ := select_rows Aᵀ hs
  refine ⟨r, c, ?_⟩
  have hcols : LinearIndependent ℝ (B.submatrix r c).col := hc
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hcols))

end

end TongWorld.ArithmeticCuts
