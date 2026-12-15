import TongWorld.ArithmeticMinor
import TongWorld.ArithmeticVolume

/-! # Singularity of small integral residuals on a denominator grid -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [Fintype I] [DecidableEq I] {d R : ℕ} {η : ℝ}

/-- A rank budget gives a divisibility bound on a nonsingular residual
even when the chosen block is smaller than the rank budget. -/
private theorem grid_det_lower (hd : 0 < d) (F T A : Matrix I I ℤ)
    (hF : F = (d:ℤ) • T - A) (hr : ((Int.castRingHom ℝ).mapMatrix A).rank ≤ R)
    (hne : F.det ≠ 0) :
    (d:ℝ)^Fintype.card I ≤ (d:ℝ)^R * |(F.det:ℝ)| := by
  have hr' : ((Int.castRingHom ℝ).mapMatrix (-A)).rank ≤ R := by
    have hneg : (Int.castRingHom ℝ).mapMatrix (-A) =
        -(1 : Matrix I I ℝ) * (Int.castRingHom ℝ).mapMatrix A := by
      rw [neg_mul, Matrix.one_mul, map_neg]
    rw [hneg]
    exact (Matrix.rank_mul_le_right _ _).trans hr
  have hdiv : (d:ℤ)^Fintype.card I ∣ (d:ℤ)^R * F.det := by
    have ht := mul_dvd_mul_left ((d:ℤ)^R) (rank_deficit_dvd_det (-A) T d)
    rw [← pow_add] at ht
    rw [hF, sub_eq_add_neg, add_comm]
    exact dvd_trans (pow_dvd_pow _ (by omega)) ht
  have hpos : 0 < |(d:ℤ)^R * F.det| := abs_pos.mpr (mul_ne_zero (by positivity) hne)
  have hl := Int.le_of_dvd hpos ((dvd_abs _ _).mpr hdiv)
  rw [abs_mul, abs_of_pos (by positivity : 0 < (d:ℤ)^R)] at hl
  exact_mod_cast hl

/-- A small Frobenius budget suffices to force a singular residual. -/
theorem singular_grid_frobenius {u : ℝ} (hd : 0 < d) (hu : 0 < u)
    (F T A : Matrix I I ℤ) (hF : F = (d:ℤ) • T - A)
    (hr : ((Int.castRingHom ℝ).mapMatrix A).rank ≤ R)
    (hsum : (∑ i, ∑ j, (F i j:ℝ)^2) ≤ (Fintype.card I:ℝ) * ((d:ℝ)*u)^2)
    (hlt : (d:ℝ)^R * u^Fintype.card I < 1) : F.det = 0 := by
  by_contra hne
  have hdet := det_le_frobenius ((Int.castRingHom ℝ).mapMatrix F)
    (mul_pos (Nat.cast_pos.mpr hd) hu) hsum
  rw [← RingHom.map_det, mul_pow] at hdet
  apply (not_le_of_gt hlt)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ)^Fintype.card I)
  rw [mul_one, mul_left_comm]
  exact (grid_det_lower hd F T A hF hr hne).trans
    (mul_le_mul_of_nonneg_left hdet (by positivity))

/-- A rank-R integral numerator forces singularity whenever the entry
bound, multiplied by the square root of the dimension, gives too small
a volume to accommodate a nonzero determinant. -/
theorem singular_grid_sqrt (hn : 0 < Fintype.card I) (hd : 0 < d) (hη : 0 ≤ η)
    (F T A : Matrix I I ℤ) (hF : F = (d:ℤ) • T - A)
    (hr : ((Int.castRingHom ℝ).mapMatrix A).rank ≤ R)
    (he : ∀ i j, |(F i j:ℝ)| ≤ (d:ℝ)*η)
    (hlt : (d:ℝ)^R * (Real.sqrt (Fintype.card I) * η)^Fintype.card I < 1) :
    F.det = 0 := by
  rcases hη.eq_or_lt with hη | hη
  · subst η
    have hz : F = 0 := by
      ext i j
      have hh := he i j
      rw [mul_zero, abs_nonpos_iff] at hh
      exact_mod_cast hh
    rw [hz, Matrix.det_zero (Fintype.card_pos_iff.mp hn)]
  let u := Real.sqrt (Fintype.card I) * η
  have hu : 0 < u := by unfold u; positivity
  have hsum : (∑ i, ∑ j, (F i j:ℝ)^2) ≤ (Fintype.card I:ℝ) * ((d:ℝ)*u)^2 := by
    calc
      _ ≤ ∑ _i : I, ∑ _j : I, ((d:ℝ)*η)^2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i j) 2
      _ = _ := by
        unfold u
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
  exact singular_grid_frobenius hd hu F T A hF hr hsum hlt

/-- A convenient entrywise criterion for a rank-one numerator. -/
theorem singular_grid (hn : 0 < Fintype.card I) (hd : 0 < d) (hη : 0 ≤ η)
    (F T A : Matrix I I ℤ) (hF : F = (d:ℤ) • T - A)
    (hr : ((Int.castRingHom ℝ).mapMatrix A).rank ≤ 1)
    (he : ∀ i j, |(F i j:ℝ)| ≤ (d:ℝ)*η)
    (hlt : (d:ℝ) * ((Fintype.card I:ℝ) * η)^Fintype.card I < 1) :
    F.det = 0 := by
  apply singular_grid_sqrt hn hd hη F T A hF hr he
  rw [pow_one]
  have hs : Real.sqrt (Fintype.card I) ≤ (Fintype.card I:ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact le_self_pow₀ (by exact_mod_cast hn) (by decide)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hs hη) _)
    (by positivity)) hlt

end TongWorld.ArithmeticCuts
