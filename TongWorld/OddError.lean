import TongWorld.CycleSequence

/-! # Size and error on the product grid for an odd cycle -/

namespace TongWorld.ArithmeticCuts

open Finset

/-- The cubic contributes three powers of the scale and each other
factor contributes two. This also works for the empty product. -/
theorem odd_denominator {l d₀ c L t T : ℕ} (D : Fin l → ℕ)
    (hd : 0 < d₀) (ht : 1 ≤ t) (hT : T ≤ L*t)
    (hD : ∀ i, t^2 ≤ D i ∧ D i ≤ L*t^2) :
    let B := (T+1)*(T^2+c*T+1)
    let d := d₀*B*∏ i, D i
    0 < d ∧ d ≤ d₀*((L+1)*(L^2+c*L+1))*L^l*t^(2*l+3) := by
  intro B d
  have hB : B ≤ ((L+1)*(L^2+c*L+1))*t^3 := by
    have h₁ : T+1 ≤ (L+1)*t := by
      rw [add_mul, one_mul]
      exact Nat.add_le_add hT ht
    have h₂ : T^2+c*T+1 ≤ (L^2+c*L+1)*t^2 := by
      have ht' : t ≤ t^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ ht
      rw [add_mul, add_mul, one_mul, ← mul_pow, mul_assoc c L]
      exact Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left hT 2)
        (Nat.mul_le_mul_left _ (hT.trans (Nat.mul_le_mul_left _ ht')))) (ht.trans ht')
    exact (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)
  have hW : (∏ i, D i) ≤ L^l*t^(2*l) := by
    apply le_trans (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => (hD i).2))
    rw [prod_const, card_univ, Fintype.card_fin, mul_pow, pow_mul]
  constructor
  · have hp : 0 < ∏ i, D i :=
      prod_pos (fun i _ => lt_of_lt_of_le (by positivity) (hD i).1)
    unfold d B
    positivity
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hB) hW).trans_eq (by rw [pow_add]; ring)

/-- After multiplication by the square of the scale, each summand
of the numerator is bounded by its coefficient times the denominator. -/
theorem odd_error {l d₀ c t T : ℕ} (D : Fin l → ℕ)
    (hd : 0 < d₀) (htT : t ≤ T) (hD : ∀ i, t^2 ≤ D i)
    (x y : ℤ) (w : Fin l → ℤ) :
    let B := (T+1)*(T^2+c*T+1)
    let W := ∏ i, D i
    let d := d₀*B*W
    let f := (W:ℤ)*(x+(T:ℤ)*y) + (B:ℤ)*∑ i, (↑(∏ j ∈ univ.erase i, D j):ℤ)*w i
    (t:ℝ)^2 * |(f:ℝ)| ≤ (d:ℝ) * (|(x:ℝ)|+|(y:ℝ)|+∑ i, |(w i:ℝ)|) := by
  intro B W d f
  let E (i : Fin l) := ∏ j ∈ univ.erase i, D j
  have hB : (T+1)*t^2 ≤ B :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left htT 2).trans
      ((Nat.le_add_right _ _).trans (Nat.le_succ _)))
  have hbase : (t:ℝ)^2*W + (t:ℝ)^2*W*T ≤ (d:ℝ) := by
    have hh : t^2*W + t^2*W*T ≤ d := by
      rw [show t^2*W + t^2*W*T = (T+1)*t^2*W by ring]
      exact Nat.mul_le_mul_right W (hB.trans (Nat.le_mul_of_pos_left _ hd))
    exact_mod_cast hh
  have hterm (i : Fin l) : (t:ℝ)^2*B*E i ≤ (d:ℝ) := by
    have hh : t^2*B*E i ≤ d := by
      have hprod : t^2 * E i ≤ W := (Nat.mul_le_mul_right _ (hD i)).trans_eq
        (mul_prod_erase _ _ (mem_univ i))
      rw [show t^2*B*E i = B*(t^2*E i) by ring]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hd) hprod
    exact_mod_cast hh
  have hxy : (t:ℝ)^2*|(W:ℝ)*((x:ℝ)+(T:ℝ)*y)| ≤ (d:ℝ)*(|(x:ℝ)|+|(y:ℝ)|) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg W), ← mul_assoc, mul_add (d:ℝ)]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (T:ℝ)), mul_add, ← mul_assoc _ (T:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (by positivity)).trans hbase) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (by positivity)).trans hbase) (abs_nonneg _))
  have hw : (t:ℝ)^2*|(B:ℝ)*∑ i, (E i:ℝ)*(w i:ℝ)| ≤ (d:ℝ)*∑ i, |(w i:ℝ)| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg B), ← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity))
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (E i)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hterm i) (abs_nonneg _)
  simp only [f, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg (t:ℝ)))
  rw [mul_add, mul_add (d:ℝ)]
  exact add_le_add hxy hw

end TongWorld.ArithmeticCuts
