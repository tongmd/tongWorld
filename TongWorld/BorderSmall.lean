import TongWorld.ArithmeticVolume
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Vanishing of a small divisible difference of adjugate products -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Replacing a column preserves the entry bound, so each Cramer
determinant admits the same volume estimate. -/
private theorem border_cramer_bound {a : ℝ} (ha : 0 < a) (B Q : Matrix J J ℤ)
    (hB : ∀ i j, |(B i j:ℝ)| ≤ a) (hQ : ∀ i j, |(Q i j:ℝ)| ≤ a) (k l : J) :
    |((B.adjugate * Q) k l:ℝ)| ≤ (((Fintype.card J:ℝ) + 1)*a)^Fintype.card J := by
  let F := B.updateCol k (fun i => Q i l)
  have hF (i j : J) : |(F i j:ℝ)| ≤ a := by
    simp only [F,Matrix.updateCol_apply]
    split
    · exact hQ i l
    · exact hB i j
  have hs : (∑ i, ∑ j, (F i j:ℝ)^2) ≤
      (Fintype.card J:ℝ) * (((Fintype.card J:ℝ) + 1)*a)^2 := by
    calc
      _ ≤ ∑ _i : J, ∑ _j : J, a^2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hF i j) 2
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg (Fintype.card J:ℝ), Nat.cast_nonneg (α := ℝ) (Fintype.card J)]
  have ht := det_le_frobenius ((Int.castRingHom ℝ).mapMatrix F) (by positivity) hs
  rw [← RingHom.map_det] at ht
  change |((B.adjugate *ᵥ (fun i => Q i l)) k:ℝ)| ≤ _
  rw [← cramer_eq_adjugate_mulVec, cramer_apply]
  exact ht

private theorem border_product_bound {a : ℝ} (ha : 0 < a) (B P Q : Matrix J J ℤ)
    (hB : ∀ i j, |(B i j:ℝ)| ≤ a) (hP : ∀ i j, |(P i j:ℝ)| ≤ a)
    (hQ : ∀ i j, |(Q i j:ℝ)| ≤ a) (k l : J) :
    |((P * B.adjugate * Q) k l:ℝ)| ≤ (((Fintype.card J:ℝ) + 1)*a)^(Fintype.card J+1) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let u := ((Fintype.card J:ℝ) + 1)*a
  calc
    _ ≤ ∑ _j : J, a * u^Fintype.card J := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul (hP k j) (border_cramer_bound ha B Q hB hQ j l)
        (abs_nonneg _) ha.le
    _ ≤ u^(Fintype.card J+1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, pow_succ']
      unfold u
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le) (by positivity)

/-- Each entry of the difference is a multiple of d^n. Under the smallness
hypothesis the Cramer bounds place its absolute value strictly below d^n. -/
theorem border_small (d : ℕ) (hd : 0 < d) (B P Q : Matrix J J ℤ) {η : ℝ} (he : 0 < η)
    (hB : ∀ i j, |(B i j:ℝ)| ≤ (d:ℝ)*η)
    (hP : ∀ i j, |(P i j:ℝ)| ≤ (d:ℝ)*η)
    (hQ : ∀ i j, |(Q i j:ℝ)| ≤ (d:ℝ)*η)
    (hdiv : ∀ k l, (d:ℤ)^Fintype.card J ∣ (P * B.adjugate * Q) k l - (Q * B.adjugate * P) k l)
    (hs : 2*(d:ℝ)*(((Fintype.card J:ℝ)+1)*η)^(Fintype.card J + 1) < 1) :
    P * B.adjugate * Q = Q * B.adjugate * P := by
  ext k l
  by_contra hne
  have hlo := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) ((dvd_abs _ _).mpr (hdiv k l))
  have hl : (d:ℝ)^Fintype.card J ≤
      |((P * B.adjugate * Q) k l:ℝ) - ((Q * B.adjugate * P) k l:ℝ)| := by
    exact_mod_cast hlo
  have ha : 0 < (d:ℝ)*η := by positivity
  have hp := border_product_bound ha B P Q hB hP hQ k l
  have hq := border_product_bound ha B Q P hB hQ hP k l
  apply (not_le_of_gt hs)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ)^Fintype.card J)
  rw [mul_one]
  refine (hl.trans ((abs_sub _ _).trans (add_le_add hp hq))).trans_eq ?_
  rw [mul_left_comm ((Fintype.card J:ℝ)+1) (d:ℝ) η, mul_pow, pow_succ (d:ℝ)]
  ring

end TongWorld.ArithmeticCuts
