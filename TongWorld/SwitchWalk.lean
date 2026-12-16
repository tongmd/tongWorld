import TongWorld.SwitchBits
import TongWorld.SwitchOrder

/-! # Following an encoded target through a checked tree -/

namespace TongWorld.ArithmeticCuts.Pencil.Duo
open Finset

variable {f : Leaf} {m i h y z w : ℕ} {L : Finset ℕ}

private def ReachedLeaf (f : Leaf) (y : ℕ) : Prop :=
  ∃ (full : Bool) (z w : ℕ), f full z w = true ∧
    (∀ i, z.testBit i = true → y.testBit i = true) ∧ (full = true → z = y)

/-- The part already scanned agrees exactly with the given word.
Only omissions below the cursor count against the remaining allowance. -/
private def Cursor (m y : ℕ) (L : Finset ℕ) (i h z : ℕ) : Prop :=
  i ≤ m ∧ (L ∩ range i).card ≤ h ∧
    ∀ j, z.testBit j = true ↔ i ≤ j ∧ y.testBit j = true

private theorem walk_branch (hy : ∀ j, y.testBit j = true ↔ j < m ∧ j ∉ L)
    (left : Cursor m y L i h (z ||| 2^i) → ReachedLeaf f y)
    (right : Cursor m y L i (h-1) z → ReachedLeaf f y) :
    Cursor m y L (i+1) h z → ReachedLeaf f y := by
  rintro ⟨hi,hl,hz⟩
  rw [range_add_one] at hl
  by_cases hm : i ∈ L
  · rw [inter_insert_of_mem hm,card_insert_of_not_mem (by simp)] at hl
    refine right ⟨by omega,by omega,fun j => ?_⟩
    rw [hz]
    by_cases he : j = i
    · simp [he,hy,hm]
    exact and_congr_left' (by omega)
  · rw [inter_insert_of_not_mem hm] at hl
    refine left ⟨by omega,hl,fun j => ?_⟩
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,hz]
    by_cases he : j = i
    · simp [he,hy,hm,show i < m by omega]
    simp [he,Ne.symm he,show i+1 ≤ j ↔ i ≤ j by omega]

private theorem walk_word (hy : ∀ j, y.testBit j = true ↔ j < m ∧ j ∉ L)
    (hw : descend f i h z w = true) :
    Cursor m y L i h z → ReachedLeaf f y := by
  induction i generalizing h z w with
  | zero =>
    rintro ⟨_,_,hz⟩
    have he : z = y := Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.mpr (by simp [hz])
    exact ⟨true,z,w >>> 1,hw,fun j hj => (hz j).mp hj |>.2,fun _ => he⟩
  | succ i ih =>
    rw [descend] at hw
    split at hw
    · rename_i hh
      rintro ⟨hi,hl,hz⟩
      have he : z ||| (2^(i+1)-1) = y := by
        apply Nat.eq_of_testBit_eq
        intro j
        apply Bool.eq_iff_iff.mpr
        simp only [Nat.testBit_or,Nat.testBit_two_pow_sub_one,Bool.or_eq_true,
          decide_eq_true_eq,hz]
        by_cases hj : j < i+1
        · have hn : j ∉ L := by
            intro hmem
            have hp := card_pos.mpr (show (L ∩ range (i+1)).Nonempty from
              ⟨j,mem_inter.mpr ⟨hmem,mem_range.mpr hj⟩⟩)
            omega
          simp [hj,hy,hn,show j < m by omega]
        simp [hj,le_of_not_gt hj]
      rw [he] at hw
      exact ⟨true,y,_,hw,fun _ h => h,fun _ => rfl⟩
    · split at hw
      · rintro ⟨_,_,hz⟩
        exact ⟨false,z,_,hw,fun j hj => ((hz j).mp hj).2,by simp⟩
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hw
      exact walk_branch hy (ih ha) (ih hb)

private theorem walk_checked (hy : ∀ j, y.testBit j = true ↔ j < m ∧ j ∉ L)
    (hc : Checked f i h z) :
    Cursor m y L i h z → ReachedLeaf f y := by
  induction hc with
  | word w hw => exact walk_word hy hw
  | fork _ _ _ left right => exact walk_branch hy left right

/-- Early termination retains only known bits. A full leaf recovers the
entire encoded target, including the case of no omissions left. -/
theorem walk_ok {f : Leaf} {m q y : ℕ} (he : Encoded m q y) (hc : Checked f m q 0) :
    ∃ (full : Bool) (z w : ℕ), f full z w = true ∧
      (∀ i, z.testBit i = true → y.testBit i = true) ∧ (full = true → z = y) := by
  obtain ⟨L,_,hl,hy⟩ := he
  refine walk_checked hy hc ⟨le_rfl,(card_le_card inter_subset_left).trans hl.le,fun j => ?_⟩
  simp [hy]
  omega

end TongWorld.ArithmeticCuts.Pencil.Duo
