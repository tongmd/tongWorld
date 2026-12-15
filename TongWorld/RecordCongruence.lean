import TongWorld.RecordResolvent
import TongWorld.RecordSpan
import TongWorld.OrbitResidue
import Mathlib.Data.ZMod.Basic

/-! # Congruences for a convolution resolvent along an arithmetic progression -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I : Type*} [AddCommGroup I] [Fintype I] [DecidableEq I]

private theorem record_det_mod (w : I → ℤ) (t : ℕ) :
    (t:ℤ) ∣ (recordSystem w t).det - 1 := by
  let φ := Int.castRingHom (ZMod t)
  have hmat : φ.mapMatrix (recordSystem w t) = 1 := by
    ext i j
    change (recordSystem w t i j : ZMod t) = (1 : Matrix I I (ZMod t)) i j
    simp only [recordSystem, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, Matrix.one_apply,
      apply_ite Int.cast, Int.cast_one, Int.cast_zero]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ t).mp
  rw [Int.cast_sub, Int.cast_one]
  change φ (recordSystem w t).det - 1 = 0
  rw [RingHom.map_det, hmat, Matrix.det_one, sub_self]

private theorem record_column_equation (w : I → ℤ) (t : ℕ) (i : I) :
    recordColumn w t i + (t:ℤ) * (∑ j, recordMatrix w i j * recordColumn w t j) =
      if i = 0 then (recordSystem w t).det else 0 := by
  have h := congrArg (fun A : Matrix I I ℤ => A i 0) (Matrix.mul_adjugate (recordSystem w t))
  change ((1 + (t:ℤ) • recordMatrix w) * (recordSystem w t).adjugate) i 0 =
    ((recordSystem w t).det • (1 : Matrix I I ℤ)) i 0 at h
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.one_apply,
    mul_ite, mul_one, mul_zero] at h
  exact h

/-- A single progression keeps the determinant coprime to M and makes
all translates of the adjugate column scalar multiples modulo the determinant. -/
theorem record_congruence (w : I → ℤ) (hw : Function.Injective (recordEigen w))
    (M : ℕ) (hM : 2 ≤ M) :
    ∃ L : ℕ, 0 < L ∧ ∀ t : ℕ, 0 < t → L ∣ t →
      let D := (recordSystem w t).det
      let r := recordColumn w t
      D ≠ 0 ∧ IsCoprime (M:ℤ) D ∧ (∀ i, (M:ℤ) ∣ (if i = 0 then D else 0) - r i) ∧
      ∃ q : I → ℤ, ∀ i g, D ∣ r (i+g) - q g * r i := by
  obtain ⟨c,hc,horbit⟩ := orbit_spans w hw
  refine ⟨M*c.natAbs, Nat.mul_pos (by omega) (Int.natAbs_pos.mpr hc), ?_⟩
  intro t _ ht D r
  have hMt : (M:ℤ) ∣ t := Int.natCast_dvd_natCast.mpr ((dvd_mul_right M _).trans ht)
  have hct : c ∣ (t:ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using (dvd_mul_left c.natAbs M).trans ht
  have hdiv : (t:ℤ) ∣ D - 1 := record_det_mod w t
  have hD : D ≠ 0 := by
    intro hzero
    have hone : M ∣ 1 := by
      simpa [hzero] using Int.natAbs_dvd_natAbs.mpr (hMt.trans hdiv)
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega : 1 < M) hone
  have hcop : IsCoprime (t:ℤ) D := by
    obtain ⟨a,ha⟩ := hdiv
    refine ⟨-a,1,?_⟩
    linear_combination ha
  refine ⟨hD,hcop.of_isCoprime_of_dvd_left hMt,?_,?_⟩
  · intro i
    rw [show (if i = 0 then D else 0) = _ from (record_column_equation w t i).symm]
    unfold r
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left hMt _
  · apply orbit_residue (recordMatrix w) _ c horbit t D
      (hcop.of_isCoprime_of_dvd_left hct) hcop r
    · intro i
      rw [show r i + (t:ℤ) * (∑ j, recordMatrix w i j * r j) =
        if i = 0 then D else 0 from record_column_equation w t i]
      split
      · exact dvd_refl _
      · exact dvd_zero _
    · intro i j g
      simp [recordMatrix]

end TongWorld.ArithmeticCuts
