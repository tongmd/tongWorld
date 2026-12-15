import TongWorld.CutIntegral
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Field.ZMod

/-! # A rank bound from one triangular half of a residual -/

namespace TongWorld.ArithmeticCuts

/-- Retain the rows with small diagonal error and no error strictly
above the diagonal. Modulo the prime, the principal submatrix on those
rows is triangular with nonzero diagonal, so its real lift has full rank. -/
theorem prime_triangle_rows {I : Type*} [LinearOrder I] [Fintype I] {R m d q : ℕ}
    (hm : Nat.Prime m) (hd : 0 < d)
    (hbad : ∀ x : ℤ, x.natAbs < q → ¬ (m:ℤ) ∣ (d:ℤ)-x)
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ)*G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j) :
    (Finset.univ.filter fun i => (F i i).natAbs < q ∧ ∀ j, i < j → F i j = 0).card ≤ R := by
  let S := Finset.univ.filter fun i => (F i i).natAbs < q ∧ ∀ j, i < j → F i j = 0
  let A : Matrix S S ℤ := Matrix.of fun i j =>
    (d:ℤ) * ((1 : Matrix S S ℤ) i j - (m:ℤ)*G i j) - F i j
  let B := (Int.castRingHom (ZMod m)).mapMatrix A
  have hmod (i j : S) : B i j = ((d:ℤ) * (1 : Matrix S S ℤ) i j - F i j : ℤ) := by
    change (A i j : ZMod m) = _
    simp [A, ZMod.natCast_self]
  have htri : B.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    rw [hmod, Matrix.one_apply_ne hij.ne, (Finset.mem_filter.mp i.property).2.2 j hij]
    simp
  haveI : Fact (Nat.Prime m) := ⟨hm⟩
  have hdet : B.det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular B htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [hmod, Matrix.one_apply_eq, mul_one, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hbad _ (Finset.mem_filter.mp i.property).2.1
  have hA : A.det ≠ 0 := by
    intro he
    apply hdet
    unfold B
    rw [← RingHom.map_det, he, map_zero]
  have hr : ((Int.castRingHom ℝ).mapMatrix A).rank = Fintype.card S := by
    apply Matrix.rank_of_isUnit
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (by change (A.det : ℝ) ≠ 0; exact_mod_cast hA)
  let U := Z.submatrix (fun i : S => i.val) (fun j : S => j.val)
  let D := Matrix.diagonal (fun _ : S => (d:ℝ))
  have hreal : (Int.castRingHom ℝ).mapMatrix A = D * U := by
    ext i j
    change (A i j : ℝ) = _
    have hrow := congrArg (fun x : ℝ => (d:ℝ)*x) (h i j)
    simp only [mul_add, mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),
      Matrix.one_apply, Subtype.val_inj] at hrow
    simp only [A, Matrix.of_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Matrix.one_apply, apply_ite Int.cast, Int.cast_one, Int.cast_zero,
      D, Matrix.diagonal_mul, U, Matrix.submatrix_apply]
    linarith only [hrow]
  rw [hreal, Fintype.card_coe] at hr
  change S.card ≤ R
  rw [← hr]
  exact (Matrix.rank_mul_le_right D U).trans
    ((rank_selection_le Z (fun i : S => i.val) (fun j : S => j.val)).trans hz)

end TongWorld.ArithmeticCuts
