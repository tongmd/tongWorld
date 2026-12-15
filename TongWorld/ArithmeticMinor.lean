import TongWorld.ArithmeticCuts
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp

/-!
# Divisibility of a nonzero minor with two arithmetic scales

If the numerator of a rational matrix has rank R, every nonvanishing
determinant term of order s takes at least s − R rows from the other
summand. When those rows carry a common integral factor, the entire
determinant has the corresponding divisibility. The argument applies
to every positive denominator and every integral modulus greater than one.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An invertible matrix cannot agree with A on more than rank A rows. -/
theorem independent_rows_le_rank (A M : Matrix I I ℝ) (S : Finset I)
    (h : ∀ i ∈ S, ∀ j, M i j = A i j) (hd : M.det ≠ 0) :
    S.card ≤ A.rank := by
  let T : Matrix S I ℝ := Matrix.of fun i j => M i j
  have hi : LinearIndependent ℝ T.row :=
    (linearIndependent_rows_of_det_ne_zero hd).comp (fun i : S => i.val) Subtype.val_injective
  have hsub : Set.range T.row ⊆ Set.range A.row := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, funext fun j => (h _ i.property j).symm⟩
  rw [← Fintype.card_coe, ← hi.rank_matrix, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row]
  exact Submodule.finrank_mono (Submodule.span_mono hsub)

/-- Pick the rows of G on S and the rows of A elsewhere. -/
private def mixedRows (G A : Matrix I I ℤ) (S : Finset I) : Matrix I I ℤ :=
  Matrix.of (S.piecewise G.row A.row)

private theorem mixedRows_factor (G A : Matrix I I ℤ) (S : Finset I) (z : ℤ) :
    (mixedRows (z • G) A S).det = z ^ S.card * (mixedRows G A S).det := by
  let M := mixedRows G A S
  have he : (mixedRows (z • G) A S).row = S.piecewise (fun i => z • M.row i) M.row := by
    funext i j
    by_cases h : i ∈ S
    · rw [Finset.piecewise_eq_of_mem _ _ _ h]
      change (S.piecewise (z • G).row A.row i) j = z * (S.piecewise G.row A.row i) j
      rw [Finset.piecewise_eq_of_mem _ _ _ h, Finset.piecewise_eq_of_mem _ _ _ h]
      rfl
    · simp [mixedRows, M, h]
  have hm := detRowAlternating.toMultilinearMap.map_piecewise_smul (fun _ => z) M.row S
  rw [← he, Finset.prod_const, smul_eq_mul] at hm
  exact hm

/-- The integer determinant is divisible by the modulus once per missing rank. -/
theorem rank_deficit_dvd_det (A G : Matrix I I ℤ) (z : ℤ) :
    z ^ (Fintype.card I - ((Int.castRingHom ℝ).mapMatrix A).rank) ∣
      (A + z • G).det := by
  have he : (A + z • G).det = ∑ S : Finset I, (mixedRows (z • G) A S).det := by
    rw [add_comm]
    exact detRowAlternating.toMultilinearMap.map_add_univ (z • G).row A.row
  rw [he]
  apply Finset.dvd_sum
  intro S _
  rw [mixedRows_factor]
  by_cases h : (mixedRows G A S).det = 0
  · simp [h]
  have hreal : ((Int.castRingHom ℝ).mapMatrix (mixedRows G A S)).det ≠ 0 := by
    rw [← RingHom.map_det]
    change ((mixedRows G A S).det : ℝ) ≠ 0
    exact_mod_cast h
  have hr := independent_rows_le_rank ((Int.castRingHom ℝ).mapMatrix A) _ Sᶜ
    (fun i hi j => by
      have hnot := Finset.mem_compl.mp hi
      simp [mixedRows, hnot]) hreal
  rw [Finset.card_compl] at hr
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

/-- Clearing a common denominator gives an exact determinant identity. -/
theorem clear_minor_denominator {m d : ℕ} (hd : 0 < d)
    (A G : Matrix I I ℤ) (B : Matrix I I ℝ)
    (hB : ∀ i j, B i j = (A i j : ℝ) / d + (m : ℝ) * G i j) :
    ((A + ((m : ℤ) * d) • G).det : ℝ) = (d : ℝ) ^ Fintype.card I * B.det := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have he : (Int.castRingHom ℝ).mapMatrix (A + ((m : ℤ) * d) • G) = (d : ℝ) • B := by
    ext i j
    change ((A i j + (m : ℤ) * d * G i j : ℤ) : ℝ) = (d : ℝ) * B i j
    rw [hB]
    push_cast
    field_simp
    ring
  change (Int.castRingHom ℝ) (A + ((m : ℤ) * d) • G).det = _
  rw [RingHom.map_det, he, Matrix.det_smul]

/-- A nonzero minor with a rational summand of denominator d and an integral
summand divisible by m. Rank is evaluated over the reals. -/
theorem arithmetic_minor_bound {m d : ℕ} (hm : 1 < m) (hd : 0 < d)
    (A G : Matrix I I ℤ) (B : Matrix I I ℝ)
    (hB : ∀ i j, B i j = (A i j : ℝ) / d + (m : ℝ) * G i j) (hdet : B.det ≠ 0) :
    (m : ℝ) ^ (Fintype.card I - ((Int.castRingHom ℝ).mapMatrix A).rank) ≤
      |B.det| * (d : ℝ) ^ ((Int.castRingHom ℝ).mapMatrix A).rank := by
  let r := ((Int.castRingHom ℝ).mapMatrix A).rank
  let s := Fintype.card I
  let D := (A + ((m : ℤ) * d) • G).det
  have hclear : (D : ℝ) = (d : ℝ) ^ s * B.det := clear_minor_denominator hd A G B hB
  have hD : D ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hclear
    exact (mul_ne_zero (by positivity : (d : ℝ)^s ≠ 0) hdet) hclear.symm
  have hdiv : ((m : ℤ) * d) ^ (s - r) ∣ D := rank_deficit_dvd_det A G _
  have hmod : 0 < ((m : ℤ) * d) ^ (s - r) := by positivity
  have hlow : |((m : ℤ) * d) ^ (s - r)| ≤ |D| :=
    Int.le_of_dvd (abs_pos.mpr hD) ((abs_dvd _ _).mpr ((dvd_abs _ _).mpr hdiv))
  rw [abs_of_pos hmod] at hlow
  have hlow' : ((m : ℝ) * d) ^ (s - r) ≤ |(D : ℝ)| := by exact_mod_cast hlow
  have hle : r ≤ s := Matrix.rank_le_card_width _
  have hd' : 0 < (d : ℝ) ^ (s - r) := by positivity
  rw [mul_pow, hclear, abs_mul, abs_of_pos (by positivity : 0 < (d : ℝ)^s)] at hlow'
  refine le_of_mul_le_mul_left ?_ hd'
  change (d : ℝ) ^ (s - r) * (m : ℝ) ^ (s - r) ≤
      (d : ℝ) ^ (s - r) * (|B.det| * (d : ℝ) ^ r)
  rw [mul_comm, mul_left_comm _ |B.det|, ← pow_add, Nat.sub_add_cancel hle, mul_comm |B.det|]
  exact hlow'

/-- An upper bound R on the local rank may come from a larger ambient matrix. -/
theorem arithmetic_minor_bound_of_rank_le {m d R : ℕ} (hm : 1 < m) (hd : 0 < d)
    (A G : Matrix I I ℤ) (B : Matrix I I ℝ)
    (hB : ∀ i j, B i j = (A i j : ℝ) / d + (m : ℝ) * G i j) (hdet : B.det ≠ 0)
    (hr : ((Int.castRingHom ℝ).mapMatrix A).rank ≤ R) :
    (m : ℝ) ^ (Fintype.card I - R) ≤ |B.det| * (d : ℝ) ^ R := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm.le
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  exact (pow_le_pow_right₀ hm' (Nat.sub_le_sub_left hr _)).trans
    ((arithmetic_minor_bound hm hd A G B hB hdet).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd' hr) (abs_nonneg _)))

omit [DecidableEq I] in
private theorem rank_rows_le {J U : Type*} [Fintype J] [Fintype U]
    (A : Matrix I J ℝ) (r : U → I) : (A.submatrix r id).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨r i, rfl⟩

omit [DecidableEq I] in
/-- Selection of rows and columns cannot increase rank, even with repetitions. -/
theorem rank_selection_le {J U V : Type*} [Fintype J] [Fintype U] [Fintype V]
    (A : Matrix I J ℝ) (r : U → I) (c : V → J) : (A.submatrix r c).rank ≤ A.rank := by
  have hr := rank_rows_le A r
  have hc := rank_rows_le (A.submatrix r id)ᵀ c
  rw [← Matrix.rank_transpose]
  exact hc.trans ((Matrix.rank_transpose _).le.trans hr)

/-- A nonzero square subdeterminant is controlled by the full numerator rank. -/
theorem arithmetic_submatrix_bound {J : Type*} [Fintype J] [DecidableEq J] {m d : ℕ}
    (hm : 1 < m) (hd : 0 < d) (A G : Matrix I I ℤ) (B : Matrix I I ℝ)
    (hB : ∀ i j, B i j = (A i j : ℝ) / d + (m : ℝ) * G i j)
    (r c : J → I) (hne : (B.submatrix r c).det ≠ 0) :
    (m : ℝ) ^ (Fintype.card J - ((Int.castRingHom ℝ).mapMatrix A).rank) ≤
      |(B.submatrix r c).det| * (d : ℝ)^((Int.castRingHom ℝ).mapMatrix A).rank :=
  arithmetic_minor_bound_of_rank_le hm hd (A.submatrix r c) (G.submatrix r c) _
    (fun i j => hB (r i) (c j)) hne (rank_selection_le ((Int.castRingHom ℝ).mapMatrix A) r c)

end
end TongWorld.ArithmeticCuts
