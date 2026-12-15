import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Coprime quadratic grids alongside a cubic on an odd cycle -/

namespace TongWorld.ArithmeticCuts

open Finset

private theorem odd_linear_coprime {a b T : ℕ} (hab : a < b) (hd : b-a ∣ T) :
    Nat.Coprime (a*T+1) (b*T+1) := by
  have ht : Nat.Coprime (a*T+1) T :=
    ((Nat.coprime_mul_right_add_right _ _ _).mpr (Nat.coprime_one_right _)).symm
  rw [show b*T+1 = a*T+1+(b-a)*T by
        rw [add_right_comm, ← add_mul, Nat.add_sub_of_le hab.le],
      Nat.coprime_self_add_right]
  exact Nat.coprime_mul_iff_right.mpr ⟨ht.of_dvd_right hd, ht⟩

/-- The resultant of the linear and quadratic polynomials is a divisor of T. -/
private theorem odd_quadratic_coprime {a c T : ℕ} (ha : c ≤ a)
    (hd : a*(a-c)+1 ∣ T) : Nat.Coprime (a*T+1) (T^2+c*T+1) := by
  obtain ⟨v,hv⟩ := hd
  have hv' : (T:ℤ) = ((a:ℤ)*(a-c)+1)*v := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub ha] using
      congrArg (fun n : ℕ => (n:ℤ)) hv
  apply Nat.isCoprime_iff_coprime.mp
  refine ⟨1+(a:ℤ)*v*(a*T+a*c-1), -(a:ℤ)^3*v, ?_⟩
  push_cast
  linear_combination (a:ℤ)*hv'

/-- Choose the slopes starting at c, so every quadratic resultant is positive.
A fixed factorial clears all resultants and differences of slopes. -/
theorem odd_scale {c K : ℕ} (hc : 3 ≤ c) (hk : 0 < K) (l : ℕ) :
    ∃ C : ℕ, ∀ t : ℕ, 1 ≤ t → ∃ (T : ℕ) (D : Fin l → ℕ),
      let B := (T+1)*(T^2+c*T+1)
      K ∣ T ∧ t ≤ T ∧ T ≤ C*t ∧ Nat.Coprime K B ∧
      (∀ i, t^2 ≤ D i ∧ D i ≤ C*t^2 ∧ D i ≡ 1 [MOD K] ∧ Nat.Coprime (D i) B) ∧
      Pairwise (fun i j => Nat.Coprime (D i) (D j)) := by
  let A := c+l
  let N := A*A+1
  let L := K * Nat.factorial N
  let C := L + (A*L+1)^2
  have hL : 0 < L := Nat.mul_pos hk (Nat.factorial_pos _)
  have hA : A ≤ N := (Nat.le_mul_of_pos_left _ (show 0 < A by unfold A; omega)).trans
    (Nat.le_succ _)
  have hdiv (t r : ℕ) (hr : 0 < r) (hr' : r ≤ N) : r ∣ L*t :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial hr hr') _) _
  let a (i : Fin l) := c+i.val
  have ha (i : Fin l) : c ≤ a i := Nat.le_add_right _ _
  have ha' (i : Fin l) : a i ≤ A := Nat.add_le_add_left i.isLt.le _
  refine ⟨C,fun t ht => ?_⟩
  let T := L*t
  let D (i : Fin l) := (a i*T+1)^2
  have hK : K ∣ T := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have htT : t ≤ T := Nat.le_mul_of_pos_left _ hL
  have hl {a b : ℕ} (hab : a < b) (hb : b ≤ A) :
      Nat.Coprime (a*T+1) (b*T+1) :=
    odd_linear_coprime hab (hdiv t _ (Nat.sub_pos_of_lt hab) (by omega))
  refine ⟨T,D,hK,htT,Nat.mul_le_mul_right _ (Nat.le_add_right _ _),?_,?_,?_⟩
  · apply Nat.Coprime.of_dvd_left hK
    rw [show T^2+c*T+1 = (T+c)*T+1 by ring]
    exact Nat.coprime_mul_iff_right.mpr
      ⟨Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _),
       (Nat.coprime_mul_right_add_right _ _ _).mpr (Nat.coprime_one_right _)⟩
  · intro i
    have hi := ha i
    refine ⟨Nat.pow_le_pow_left (htT.trans ((Nat.le_mul_of_pos_left _
      (show 0 < a i by omega)).trans (Nat.le_succ _))) 2,?_,?_,?_⟩
    · have hub : a i*T+1 ≤ (A*L+1)*t := by
        rw [add_mul (A*L) 1 t, one_mul, mul_assoc A L t]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (ha' i)) ht
      calc
        D i ≤ ((A*L+1)*t)^2 := Nat.pow_le_pow_left hub _
        _ = (A*L+1)^2*t^2 := mul_pow _ _ _
        _ ≤ C*t^2 := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    · simpa only [mul_zero, zero_add, one_pow] using
        (((Nat.modEq_zero_iff_dvd.mpr hK).mul_left (a i)).add_right 1).pow 2
    · apply Nat.Coprime.pow_left
      apply Nat.coprime_mul_iff_right.mpr
      constructor
      · simpa only [one_mul] using (hl (show 1 < a i by omega) (ha' i)).symm
      · apply odd_quadratic_coprime hi
        exact hdiv t _ (Nat.succ_pos _) (Nat.succ_le_succ
          (Nat.mul_le_mul (ha' i) ((Nat.sub_le _ _).trans (ha' i))))
  · intro i j hij
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_right
    have hne : a i ≠ a j := fun h => hij (Fin.ext (Nat.add_left_cancel h))
    rcases lt_or_gt_of_ne hne with h | h
    · exact hl h (ha' j)
    · exact (hl h (ha' i)).symm

end TongWorld.ArithmeticCuts
