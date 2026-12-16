import TongWorld.DuoBits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

/-! # Reading the target mask from a verified scan -/

namespace TongWorld.ArithmeticCuts.Pencil.Duo
open Finset

private theorem scan_aux {m u q : ℕ} {tie : Bool} (hm : 0 < m) (L : Finset ℕ)
    (i h y w : ℕ) (hi : i ≤ m) (hl : (L ∩ range i).card ≤ h)
    (hy : ∀ j < m, y.testBit j = true → j ∉ L)
    (ht : i < m → y.testBit (m-1) = false → m-1 ∈ L)
    (hw : i = m → w % 2 = 0 ∨ h = 0)
    (hc : scan m u q tie i h y w = true) :
    ∃ a z : ℕ, matching m u a tie (q+1) 0 z = true ∧
      (∀ j < m, a.testBit j = true → j ∉ L) ∧ (a.testBit (m-1) = false → m-1 ∈ L) := by
  induction i generalizing h y w with
  | zero => exact ⟨y,w,hc,hy,ht hm⟩
  | succ i ih =>
    rw [scan] at hc
    split at hc
    · rename_i hz
      refine ⟨_,w,hc,?_,?_⟩
      · intro j hj hb hjL
        simp only [Nat.testBit_or,Nat.testBit_two_pow_sub_one,Bool.or_eq_true,
          decide_eq_true_eq] at hb
        rcases hb with hb|hb
        · exact hy j hj hb hjL
        have hp := card_pos.mpr (show (L ∩ range (i+1)).Nonempty from
          ⟨j,mem_inter.mpr ⟨hjL,mem_range.mpr hb⟩⟩)
        omega
      · intro hb
        by_cases he : i+1=m
        · simp [he,show m-1<m by omega] at hb
        apply ht (by omega)
        by_contra! hn
        simp [hn] at hb
    · rename_i hn
      split at hc
      · rename_i ho
        have hlt : i+1 < m := by
          by_contra! hge
          have := hw (by omega)
          omega
        exact ⟨y,_,hc,hy,ht hlt⟩
      · simp only [Bool.and_eq_true] at hc
        rw [range_add_one] at hl
        by_cases hmL : i ∈ L
        · rw [inter_insert_of_mem hmL,card_insert_of_not_mem (by simp)] at hl
          refine ih (h-1) y _ (by omega) (by omega) hy ?_ (by omega) hc.2
          intro _ hb
          by_cases he : i=m-1
          · exact he ▸ hmL
          exact ht (by omega) hb
        · rw [inter_insert_of_not_mem hmL] at hl
          refine ih h (y ||| 2^i) _ (by omega) hl ?_ ?_ (by omega) hc.1
          · intro j hj hb
            simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
              decide_eq_true_eq] at hb
            rcases hb with hb|rfl
            · exact hy j hj hb
            exact hmL
          · intro _ hb
            by_cases he : i=m-1
            · simp [he,Nat.testBit_two_pow] at hb
            apply ht (by omega)
            by_contra! hn'
            simp [hn'] at hb

/-- The first split fixes the highest position. Later leaves can omit
additional available positions without changing that decision. -/
theorem scan_sound {m u q w : ℕ} {tie : Bool} (hm : 0 < m) (L : Finset ℕ)
    (hl : L.card ≤ q) (hw : w % 2 = 0 ∨ q = 0)
    (hc : scan m u q tie m q 0 w = true) :
    ∃ y z : ℕ, matching m u y tie (q+1) 0 z = true ∧
      (∀ i < m, y.testBit i = true → i ∉ L) ∧ (y.testBit (m-1) = false → m-1 ∈ L) := by
  exact scan_aux hm L m q 0 w le_rfl ((card_le_card inter_subset_left).trans hl)
    (by simp) (by omega) (fun _ => hw) hc

end TongWorld.ArithmeticCuts.Pencil.Duo
