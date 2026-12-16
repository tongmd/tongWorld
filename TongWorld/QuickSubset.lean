import TongWorld.QuickRows
import TongWorld.EvenRows

/-! # Enlarging a rectangular table of triangular certificates -/

namespace TongWorld.ArithmeticCuts.TriCut.Quick
open RectRows
abbrev Masks := ℕ × ℕ × ℕ

private theorem stripe_lt (xs : List ℕ) (d a z : ℕ) :
    RectRows.stripe xs d a z < 2^(xs.length*d) := by
  induction xs with
  | nil => simp [RectRows.stripe]
  | cons x xs ih =>
    change ((if x &&& a = a then z % 2^d else 0) |||
      (RectRows.stripe xs d a z <<< d)) < 2^((xs.length+1)*d)
    rw [Nat.add_mul,one_mul]
    apply Nat.or_lt_two_pow
    · apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show d ≤ xs.length*d+d by omega))
      split
      · exact Nat.mod_lt _ (Nat.two_pow_pos d)
      · exact Nat.two_pow_pos d
    · rw [Nat.shiftLeft_eq,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos d)

private theorem box_lt (ly lz : List ℕ) (x a b c : ℕ) :
    RectRows.box ly lz x a b c < 2^(ly.length*lz.length) := by
  unfold RectRows.box
  split
  · apply stripe_lt
  · apply Nat.two_pow_pos

private def area (ly lz : List ℕ) (x : ℕ) (s : Masks) :=
  RectRows.box ly lz x s.1 s.2.1 s.2.2 |||
    RectRows.box ly lz x s.2.2 s.1 s.2.1 ||| RectRows.box ly lz x s.2.1 s.2.2 s.1

private theorem bound (ly lz : List ℕ) (x : ℕ) (bank : List Masks) :
    rectCoverRow ly lz bank x < 2^(ly.length*lz.length) := by
  induction bank with
  | nil => exact Nat.two_pow_pos _
  | cons s bank ih =>
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow
      (Nat.or_lt_two_pow (box_lt ..) (box_lt ..)) (box_lt ..)) ih

private theorem bit_iff (ly lz : List ℕ) (x k : ℕ) (bank : List Masks) :
    (rectCoverRow ly lz bank x).testBit k = true ↔
    ∃ s ∈ bank, (area ly lz x s).testBit k = true := by
  induction bank with
  | nil => simp [rectCoverRow]
  | cons s bank ih =>
    change (area ly lz x s ||| rectCoverRow ly lz bank x).testBit k = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp

theorem enlarge {lx ly lz : List ℕ} {u v : List Masks}
    (hs : u ⊆ v) (h : RectRowsCover lx ly lz u) : RectRowsCover lx ly lz v := by
  intro x hx
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < ly.length*lz.length
  · have ht : (rectCoverRow ly lz u x).testBit k = true := by
      rw [h x hx,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hk
    obtain ⟨s,hs',hb⟩ := (bit_iff ..).mp ht
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true hk]
    exact (bit_iff ..).mpr ⟨s,hs hs',hb⟩
  · rw [Nat.testBit_two_pow_sub_one,decide_eq_false hk]
    exact Nat.testBit_eq_false_of_lt ((bound ly lz x v).trans_le
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt hk)))

theorem low_prefix {labels : List ℕ} {u v : List Masks} {k : ℕ}
    (he : u = v.take k) (h : RowsCover labels u) : RowsCover labels v :=
  enlarge (lx:=labels) (ly:=labels) (lz:=labels) (he.symm ▸ List.take_subset _ _) h

def upper (m : Masks) : Bool :=
  Nat.beq (Nat.mod (Nat.lor m.1 (Nat.lor m.2.1 m.2.2)) 256) 0

theorem high_filter {lx ly lz : List ℕ} {u v : List Masks}
    (he : u = v.filter upper) (h : RectRowsCover lx ly lz u) : RectRowsCover lx ly lz v :=
  enlarge (by rw [he]; exact fun _ hm => (List.mem_filter.mp hm).1) h

end TongWorld.ArithmeticCuts.TriCut.Quick
