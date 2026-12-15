import TongWorld.ArithmeticMinor
import TongWorld.ArithmeticRank

/-!
# A large minor of the residual matrix

Subtracting a real matrix of rank at most R from an integral matrix
congruent to the identity removes at most R independent rows. The same
rank constraint saves all but R factors of the common denominator in
each nonzero residual minor.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem sum_rank_bound (E Z : Matrix I I ℝ) :
    (E + Z).rank ≤ E.rank + Z.rank := by
  simp only [Matrix.rank_eq_finrank_span_row]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_sup.mpr ⟨E.row i, Submodule.subset_span ⟨i,rfl⟩,
    Z.row i, Submodule.subset_span ⟨i,rfl⟩, rfl⟩

/-- A nonvanishing determinant of an integral matrix perturbed by a
numerator of rank at most R has absolute value at least 1/d^R. -/
private theorem residual_det_bound {d R : ℕ} (hd : 0 < d)
    (A H : Matrix I I ℤ) (B : Matrix I I ℝ)
    (hB : ∀ i j, B i j = (A i j : ℝ) / d + H i j)
    (hr : ((Int.castRingHom ℝ).mapMatrix A).rank ≤ R) (hne : B.det ≠ 0) :
    1 ≤ (d : ℝ)^R * |B.det| := by
  let D := (A + (d : ℤ) • H).det
  have hc : (D : ℝ) = (d : ℝ) ^ Fintype.card I * B.det := by
    simpa [D] using clear_minor_denominator (m := 1) hd A H B (by simpa using hB)
  have hD : D ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hc
    exact (mul_ne_zero (by positivity : (d : ℝ) ^ Fintype.card I ≠ 0) hne) hc.symm
  have hdiv : (d : ℤ) ^ Fintype.card I ∣ (d : ℤ)^R * D := by
    have ht := mul_dvd_mul_left ((d : ℤ)^R) (rank_deficit_dvd_det A H d)
    rw [← pow_add] at ht
    exact dvd_trans (pow_dvd_pow _ (by omega)) ht
  have hp : 0 < |(d : ℤ)^R * D| := abs_pos.mpr (mul_ne_zero (by positivity) hD)
  have hl := Int.le_of_dvd hp ((dvd_abs _ _).mpr hdiv)
  have hl' : (d : ℝ) ^ Fintype.card I ≤ |(d : ℝ)^R * D| := by exact_mod_cast hl
  rw [hc, mul_left_comm, abs_mul, abs_of_pos (by positivity : 0 < (d : ℝ) ^ Fintype.card I),
    abs_mul, abs_of_pos (by positivity : 0 < (d : ℝ)^R)] at hl'
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (d : ℝ) ^ Fintype.card I)
  simpa only [mul_one] using hl'

/-- On an identity cut, some residual minor of order at least N−R has
absolute determinant at least 1/d^R, even for a composite modulus. -/
theorem rank_residual_minor {m d R : ℕ} (hm : 1 < m) (hd : 0 < d)
    (A G : Matrix I I ℤ) (Z E : Matrix I I ℝ)
    (ha : ∀ i j, Z i j = (A i j : ℝ) / d) (hz : Z.rank ≤ R)
    (h : Z + (m : ℝ) • G.map (Int.cast : ℤ → ℝ) + E = 1) :
    ∃ s : ℕ, Fintype.card I ≤ s + R ∧
      ∃ r c : Fin s ↪ I, 1 ≤ (d : ℝ)^R * |(E.submatrix r c).det| := by
  let H : Matrix I I ℤ := 1 - (m : ℤ) • G
  have hmod : (Int.castRingHom (ZMod m)).mapMatrix H = 1 := by
    ext i j
    change (↑((1 : Matrix I I ℤ) i j - (m : ℤ) * G i j) : ZMod m) = _
    simp [Matrix.one_apply, ZMod.natCast_self, apply_ite Int.cast]
  have hH : (Int.castRingHom ℝ).mapMatrix H = E + Z := by
    rw [add_comm, eq_sub_iff_add_eq.mpr
      (show Z + E + (m : ℝ) • G.map (Int.cast : ℤ → ℝ) = 1 by rw [add_right_comm, h])]
    ext i j
    change (↑((1 : Matrix I I ℤ) i j - (m : ℤ) * G i j) : ℝ) =
      (1 : Matrix I I ℝ) i j - (m : ℝ) * (G i j : ℝ)
    simp [Matrix.one_apply, apply_ite Int.cast]
  have hfull := congruent_identity hm H hmod
  rw [hH] at hfull
  have hr : Fintype.card I ≤ E.rank + R := by
    rw [← hfull]
    exact (sum_rank_bound E Z).trans (Nat.add_le_add_left hz _)
  have hA : (Int.castRingHom ℝ).mapMatrix (-A) = (-(d : ℝ) • (1 : Matrix I I ℝ)) * Z := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext i j
    change (↑(-A i j) : ℝ) = -(d : ℝ) * Z i j
    rw [ha, Int.cast_neg]
    have hd' : (d : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hnum : ((Int.castRingHom ℝ).mapMatrix (-A)).rank ≤ R := by
    rw [hA]
    exact (Matrix.rank_mul_le_right _ _).trans hz
  have hE (i j : I) : E i j = ((-A) i j : ℝ) / d + H i j := by
    have hh : (H i j : ℝ) = E i j + Z i j := congrArg (fun B => B i j) hH
    rw [hh, ha, Matrix.neg_apply, Int.cast_neg, neg_div]
    ring
  obtain ⟨r,c,hdet⟩ := exists_rank_minor E
  refine ⟨E.rank, hr, r, c, residual_det_bound hd ((-A).submatrix r c)
    (H.submatrix r c) _ (fun i j => hE (r i) (c j)) ?_ hdet⟩
  exact (rank_selection_le ((Int.castRingHom ℝ).mapMatrix (-A)) r c).trans hnum

/-- On an identity cut, some residual minor of order at least N−1 has
absolute determinant at least 1/d, even for a composite modulus. -/
theorem residual_minor {m d : ℕ} (hm : 1 < m) (hd : 0 < d)
    (A G : Matrix I I ℤ) (Z E : Matrix I I ℝ)
    (ha : ∀ i j, Z i j = (A i j : ℝ) / d) (hz : Z.rank ≤ 1)
    (h : Z + (m : ℝ) • G.map (Int.cast : ℤ → ℝ) + E = 1) :
    ∃ s : ℕ, Fintype.card I ≤ s + 1 ∧
      ∃ r c : Fin s ↪ I, 1 ≤ (d : ℝ) * |(E.submatrix r c).det| := by
  simpa only [pow_one] using rank_residual_minor hm hd A G Z E ha hz h

end
end TongWorld.ArithmeticCuts
