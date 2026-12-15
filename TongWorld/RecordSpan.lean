import TongWorld.RecordOrbit
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # The first-row orbit of a convolution matrix with simple spectrum -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [AddCommGroup I] [Fintype I] [DecidableEq I]

/-- Powers of the convolution matrix act on characters by the same powers
of their eigenvalues. -/
theorem record_power_eigenvector (w : I → ℤ) (χ : AddChar I ℂ) (k : ℕ) (i : I) :
    ∑ j, ((recordMatrix w ^ k) i j:ℂ) * χ j = recordEigen w χ ^ k * χ i := by
  induction k with
  | zero => simp [Matrix.one_apply, apply_ite Int.cast]
  | succ k ih =>
    rw [pow_succ, pow_succ']
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = recordEigen w χ * (∑ j, ((recordMatrix w ^ k) i j:ℂ) * χ j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [mul_assoc, ← Finset.mul_sum, record_eigenvector]
        ring
      _ = _ := by rw [ih, mul_assoc]

/-- After multiplying by a single nonzero integer, every coordinate row is
an integral combination of the first rows of the first |I| powers. -/
theorem orbit_spans (w : I → ℤ) (hw : Function.Injective (recordEigen w)) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ g : I, ∃ v : Fin (Fintype.card I) → ℤ, ∀ j : I,
      (∑ k : Fin (Fintype.card I), v k * (recordMatrix w ^ k.val) 0 j) =
        if j = g then c else 0 := by
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  let χ : Fin n ≃ AddChar I ℂ := (Fintype.equivFinOfCardEq AddChar.card_eq).symm
  let A : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun k j => (recordMatrix w ^ k.val) 0 (e.symm j)
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j t => χ t (e.symm j)
  let eig := fun t => recordEigen w (χ t)
  have hv : (Int.castRingHom ℂ).mapMatrix A * Q = (Matrix.vandermonde eig).transpose := by
    ext k t
    rw [Matrix.mul_apply]
    change (∑ j : Fin n, ((recordMatrix w ^ k.val) 0 (e.symm j):ℂ) * χ t (e.symm j)) =
      recordEigen w (χ t) ^ k.val
    rw [e.symm.sum_comp (fun j => ((recordMatrix w ^ k.val) 0 j:ℂ) * χ t j),
      record_power_eigenvector, AddChar.map_zero_eq_one, mul_one]
  have hA : A.det ≠ 0 := by
    intro hz
    have heig : Function.Injective eig := hw.comp χ.injective
    apply Matrix.det_vandermonde_ne_zero_iff.mpr heig
    rw [← Matrix.det_transpose, ← hv, Matrix.det_mul, ← RingHom.map_det, hz, map_zero, zero_mul]
  refine ⟨A.det,hA,fun g => ⟨fun k => A.adjugate (e g) k, fun j => ?_⟩⟩
  have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℤ => B (e g) (e j))
    (Matrix.adjugate_mul A)
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    e.injective.eq_iff, mul_ite, mul_one, mul_zero] at he
  simpa only [A, Matrix.of_apply, e.symm_apply_apply, eq_comm] using he

end TongWorld.ArithmeticCuts
