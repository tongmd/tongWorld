import TongWorld.OddDetect
import TongWorld.MiddlePivot
import TongWorld.PencilSelect

/-! # Selecting low masks by a bit array over subsets

Bit j of an array corresponds to the subset with binary code j. Splitting
at the largest position doubles the width of the array. This lets one
kernel equality check the selection rule for every possible pivot set.
-/

namespace TongWorld.ArithmeticCuts.TriCut.MaskArray

open Finset Pencil Module
variable {n k c x : ℕ} {K : Type*} [Field K]

private def code (S : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => code S j + if j ∈ S then 2^j else 0

private def supersets (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let a := supersets x j
    (a <<< 2^j) ||| (if x.testBit j then 0 else a % 2^(2^j))

private def marked (n : ℕ) (xs : List ℕ) :=
  xs.foldr (fun x v => supersets x n ||| v) 0

private def threshold : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | j+1, k => threshold j k ||| (threshold j (k-1) <<< 2^j)

private def required (n k c : ℕ) :=
  threshold n k &&& marked n ((List.range (c+1)).map (fun i => 2^i))

def Covers (n k c : ℕ) (xs : List ℕ) : Prop :=
  required n k c &&& marked n xs = required n k c

instance (n k c : ℕ) (xs : List ℕ) : Decidable (Covers n k c xs) := by
  unfold Covers
  infer_instance

private theorem code_lt (S : Finset ℕ) (n : ℕ) : code S n < 2^n := by
  induction n with
  | zero => simp [code]
  | succ n ih => rw [code,pow_succ]; split <;> omega

private theorem above_iff (S : Finset ℕ) :
    (supersets x n).testBit (code S n) = true ↔ ∀ i < n, x.testBit i = true → i ∈ S := by
  induction n with
  | zero => simp [supersets,code]
  | succ n ih =>
    have hb := code_lt S n
    rw [supersets,code,Nat.forall_lt_succ_right]
    cases hx : x.testBit n <;> by_cases h : n ∈ S <;>
      simp [h,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,not_le.mpr hb,hb,ih]

private theorem marked_iff (S : Finset ℕ) (xs : List ℕ) :
    (marked n xs).testBit (code S n) = true ↔
      ∃ x ∈ xs, ∀ i < n, x.testBit i = true → i ∈ S := by
  induction xs with
  | nil => simp [marked]
  | cons x xs ih =>
    change (supersets x n ||| marked n xs).testBit (code S n) = true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,above_iff,ih,List.mem_cons]
    simp

private theorem enough (S : Finset ℕ) (hk : k ≤ (S ∩ range n).card) :
    (threshold n k).testBit (code S n) = true := by
  induction n generalizing k with
  | zero => simp at hk; simp [threshold,code,hk]
  | succ n ih =>
    rw [threshold,code,Nat.testBit_or,Bool.or_eq_true]
    by_cases h : n ∈ S
    · have hm : S ∩ range (n+1) = insert n (S ∩ range n) := by
        ext i
        rw [range_add_one]
        by_cases he : i=n <;> simp [he,h]
      rw [hm,card_insert_of_not_mem (by simp)] at hk
      right
      simp [h,Nat.testBit_shiftLeft,ih (show k-1 ≤ (S ∩ range n).card by omega)]
    · have hm : S ∩ range (n+1) = S ∩ range n := by
        ext i
        rw [range_add_one]
        by_cases he : i=n <;> simp [he,h]
      rw [hm] at hk
      left
      simp [h,ih hk]

theorem select {labels : List ℕ} {A : Table n K} {r : ℕ}
    (hc : Covers n k c labels) (hr : r+k ≤ n)
    (ha : (flat A).rank ≤ r) (h : LowAt c A) :
    ∃ x ∈ labels, Contains (orders A) x := by
  let S := (pivots (null A)).image Fin.val
  have hin (i : Fin n) : i.val ∈ S ↔ orders A i := by
    simp [S,mem_pivots,orders,null,Fin.val_inj]
  have hcard : k ≤ (S ∩ range n).card := by
    have hs : S ⊆ range n := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr j.isLt
    rw [inter_eq_left.mpr hs]
    unfold S
    rw [card_image_of_injective _ Fin.val_injective]
    have hsz := null_size A
    exact (Nat.le_of_add_le_add_left ((Nat.add_le_add_right ha k).trans (hr.trans_eq hsz.symm))).trans (pivots_rank _)
  have hlow : (required n k c).testBit (code S n) = true := by
    obtain ⟨i,hi,ho⟩ := h
    simp only [required,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨enough S hcard,(marked_iff S _).mpr
      ⟨2^i.val,List.mem_map.mpr ⟨i.val,List.mem_range.mpr (by omega),rfl⟩,?_⟩⟩
    intro j _ he
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at he
    subst j
    exact (hin i).mpr ho
  have he := congrArg (fun v : ℕ => v.testBit (code S n)) hc
  simp only [Nat.testBit_and,hlow,Bool.true_and] at he
  obtain ⟨x,hx,hs⟩ := (marked_iff S labels).mp he
  exact ⟨x,hx,fun i hi => (hin i).mp (hs i.val i.isLt hi)⟩

end TongWorld.ArithmeticCuts.TriCut.MaskArray
