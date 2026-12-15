import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # A symmetric sequence for two products on an odd cycle

At radius r a cycle of length 2r+1 has a center and r pairs of
equidistant sites. Starting at the farthest pair, build a solution of
the second-order recurrence toward the center. The second coordinate
accumulates the terms up to the current radius.
-/

namespace TongWorld.ArithmeticCuts

private def radial (u : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | r+1 => let (a,d) := radial u r
           (a + u*d, a + (u+1)*d)

def radialTerm (u r : ℕ) : ℕ := (radial u r).1
private def radialSum (u r : ℕ) : ℕ := (radial u r).2

def radialDen (u : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => radialTerm u (r+1) + 2*radialSum u r

variable {u r t m : ℕ}

private theorem term_step (u r : ℕ) :
    radialTerm u (r+1) = radialTerm u r + u*radialSum u r := by
  simp only [radialTerm,radialSum,radial]

private theorem sum_step (u r : ℕ) :
    radialSum u (r+1) = radialTerm u r + (u+1)*radialSum u r := by
  simp only [radialTerm,radialSum,radial]

private theorem term_le (u r : ℕ) : radialTerm u r ≤ radialSum u r := by
  cases r with
  | zero => exact le_rfl
  | succ r => rw [term_step,sum_step,add_mul,one_mul]; omega

private theorem term_mono (u : ℕ) : Monotone (radialTerm u) :=
  monotone_nat_of_le_succ fun r => by rw [term_step]; omega

theorem radial_size (u r : ℕ) : 1 ≤ radialDen u r ∧ radialDen u r ≤ (u+3)^r := by
  induction r with
  | zero => simp [radialDen,radial]
  | succ r ih =>
    have hs : radialSum u r ≤ radialDen u r := by
      cases r with
      | zero => exact le_rfl
      | succ r => rw [radialDen,term_step,sum_step,add_mul,one_mul]; omega
    have ht := term_le u r
    rw [radialDen,term_step,pow_succ']
    constructor
    · have h₀ : 1 ≤ radialTerm u r := term_mono u (Nat.zero_le r)
      omega
    · refine le_trans ?_ (Nat.mul_le_mul_left (u+3) (hs.trans ih.2))
      rw [add_mul]
      omega

private theorem den_gap (hm : 2 ≤ m) (t r : ℕ) :
    t*(radialDen (m*t) (r+1) - radialTerm (m*t) (r+1)) ≤ radialDen (m*t) (r+1) := by
  rw [radialDen,Nat.add_sub_cancel_left,term_step,← mul_assoc,mul_comm t 2]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right t hm)).trans (by omega)

private theorem term_rec (u r : ℕ) :
    radialTerm u (r+2) + radialTerm u r = (u+2)*radialTerm u (r+1) := by
  rw [term_step u (r+1),term_step u r,sum_step]
  ring

private theorem term_center (u r : ℕ) :
    2*radialTerm u r + u*radialDen u (r+1) = (u+2)*radialTerm u (r+1) := by
  rw [radialDen,term_step]
  ring

private def radialIndex (r i : ℕ) := if i ≤ r then r-i else i-(r+1)

def radialCycle (u r k : ℕ) : ℕ :=
  radialTerm u (radialIndex r (k % (2*r+1)))

/-- The grid times the center spike differs from this sequence by at
most a fraction 1/t of the grid at every index. -/
theorem radial_error (hr : 0 < r) (hm : 2 ≤ m) (t k : ℕ) :
    t*(radialDen (m*t) r * (if k % (2*r+1) = 0 then 1 else 0) -
       (radialCycle (m*t) r k : ℤ)).natAbs ≤ radialDen (m*t) r := by
  obtain _|r := r
  · omega
  let i := k % (2*(r+1)+1)
  have hi : i < 2*(r+1)+1 := Nat.mod_lt k (by omega)
  unfold radialCycle
  by_cases hz : i = 0
  · change t*((radialDen (m*t) (r+1):ℤ) * (if i = 0 then 1 else 0) -
      (radialTerm (m*t) (radialIndex (r+1) i):ℤ)).natAbs ≤ _
    rw [if_pos hz,hz,mul_one,show radialIndex (r+1) 0 = r+1 by simp [radialIndex],
      ← Nat.cast_sub (show radialTerm (m*t) (r+1) ≤ radialDen (m*t) (r+1)
        by rw [radialDen]; omega),Int.natAbs_natCast]
    exact den_gap hm t r
  · change t*((radialDen (m*t) (r+1):ℤ) * (if i = 0 then 1 else 0) -
      (radialTerm (m*t) (radialIndex (r+1) i):ℤ)).natAbs ≤ _
    rw [if_neg hz,mul_zero,zero_sub,Int.natAbs_neg,Int.natAbs_natCast]
    have hj : radialIndex (r+1) i ≤ r := by unfold radialIndex; split <;> omega
    refine le_trans (Nat.mul_le_mul_left t ((term_mono _ hj).trans (term_le _ _))) ?_
    rw [radialDen,term_step]
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left t
      (show 0 < m by omega))).trans (by omega)

private theorem near_pair (u : ℕ) :
    radialTerm u 1 + radialTerm u 0 = (u+2)*radialTerm u 0 := by
  simp [radialTerm,radial]
  omega

private theorem index_rec {i : ℕ} (hr : 0 < r) (hi : i < 2*r) (u : ℕ) :
    radialTerm u (radialIndex r ((i+2) % (2*r+1))) +
    radialTerm u (radialIndex r i) = (u+2)*radialTerm u (radialIndex r ((i+1) % (2*r+1))) := by
  have hi1 : (i+1) % (2*r+1) = i+1 := Nat.mod_eq_of_lt (by omega)
  have ht : radialIndex r ((i+2) % (2*r+1)) = radialIndex r (i+2) := by
    by_cases h : i+2 < 2*r+1
    · rw [Nat.mod_eq_of_lt h]
    rw [show i+2 = 2*r+1 by omega,Nat.mod_self]
    unfold radialIndex
    split_ifs <;> omega
  rw [hi1,ht]
  rcases lt_trichotomy (i+1) r with h|h|h
  · rw [show radialIndex r i = r-(i+2)+2 by unfold radialIndex; split <;> omega,
        show radialIndex r (i+1) = r-(i+2)+1 by unfold radialIndex; split <;> omega,
        show radialIndex r (i+2) = r-(i+2) by unfold radialIndex; split <;> omega,add_comm]
    exact term_rec u _
  · rw [show radialIndex r i = 1 by unfold radialIndex; split <;> omega,
        show radialIndex r (i+1) = 0 by unfold radialIndex; split <;> omega,
        show radialIndex r (i+2) = 0 by unfold radialIndex; split <;> omega,add_comm]
    exact near_pair u
  · by_cases h' : i = r
    · rw [show radialIndex r i = 0 by unfold radialIndex; split <;> omega,
          show radialIndex r (i+1) = 0 by unfold radialIndex; split <;> omega,
          show radialIndex r (i+2) = 1 by unfold radialIndex; split <;> omega]
      exact near_pair u
    rw [show radialIndex r (i+2) = radialIndex r i+2 by unfold radialIndex; split_ifs <;> omega,
        show radialIndex r (i+1) = radialIndex r i+1 by unfold radialIndex; split_ifs <;> omega]
    exact term_rec u _

/-- The only defect of the integer recurrence occurs when the middle
index is the center. Its magnitude there is u times the denominator. -/
theorem radial_recurrence (hr : 0 < r) (u k : ℕ) :
    radialCycle u r (k+2) + radialCycle u r k +
      (if k % (2*r+1) = 2*r then u*radialDen u r else 0) =
    (u+2)*radialCycle u r (k+1) := by
  unfold radialCycle
  rw [← Nat.mod_add_mod k (2*r+1) 2,← Nat.mod_add_mod k (2*r+1) 1]
  have hk := Nat.mod_lt k (show 0 < 2*r+1 by omega)
  split
  next h =>
    rw [h,Nat.mod_self,show (2*r+2) % (2*r+1) = 1 by
      rw [Nat.mod_eq_sub_mod (by omega),show 2*r+2-(2*r+1)=1 by omega,Nat.mod_eq_of_lt (by omega)]]
    obtain _|r := r
    · omega
    rw [show radialIndex (r+1) 1 = r by unfold radialIndex; split <;> omega,
      show radialIndex (r+1) (2*(r+1)) = r by unfold radialIndex; split <;> omega,
      show radialIndex (r+1) 0 = r+1 by simp [radialIndex],← two_mul]
    exact term_center u r
  next h => rw [add_zero]; exact index_rec hr (by omega) u

end TongWorld.ArithmeticCuts
