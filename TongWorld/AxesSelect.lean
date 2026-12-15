import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-! # Choosing the two shifts in a three-slice minor -/

namespace TongWorld.ArithmeticCuts

open Finset
variable {n R t : ℕ}

private theorem axes_forbidden (hnt : 2*t ≤ n) (Y : Finset ℕ)
    (hy : Y.card ≤ R) (hyl : ∀ i < t, i ∈ Y) (hyh : ∃ i ∈ Y, n-t ≤ i) :
    t < R ∧ ∃ S : Finset ℕ, S.card ≤ t*(R-t-1) ∧
      ∀ q, 2*t ≤ q → q ≤ n-t → ∀ i : Fin t, n-q+i.val ∈ Y → q ∈ S := by
  obtain ⟨a,ha,ha'⟩ := hyh
  let E := insert a (range t)
  have he : E ⊆ Y := insert_subset ha fun i hi => hyl i (mem_range.mp hi)
  have hc : E.card = t+1 := by
    rw [show E = insert a (range t) from rfl, card_insert_of_not_mem, card_range]
    simpa only [mem_range] using (show ¬ a < t by omega)
  have ht := card_le_card he
  refine ⟨by omega, ((range t) ×ˢ (Y \ E)).image (fun x => n + x.1 - x.2), ?_, ?_⟩
  · apply card_image_le.trans
    rw [card_product, card_range, card_sdiff he, hc]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro q hq hq' i hi
    apply mem_image.mpr
    refine ⟨(i.val,n-q+i.val), mem_product.mpr ⟨mem_range.mpr i.isLt,
      mem_sdiff.mpr ⟨hi, ?_⟩⟩, ?_⟩
    · simp only [E, mem_insert, mem_range]
      omega
    · change n + i.val - (n-q+i.val) = q
      omega

private theorem axes_count (ht : t < R) (hn : R + R^2 / 2 ≤ n) :
    (R-t) + t*(R-t-1) + t*(R-t-1) < n-t+1-2*t := by
  have hs : 4 * (t*(R-t)) ≤ R^2 := by
    zify [ht.le]
    nlinarith [sq_nonneg ((R:ℤ) - 2*t)]
  have he : t*(R-t-1) + t = t*(R-t) := by
    rw [← Nat.mul_succ, show (R-t-1).succ = R-t by omega]
  omega

/-- X,Y,Z list the missing leading valuations in the three kernels.
A second shift avoids X and leaves t consecutive valuations available
in each of the other two kernels. -/
theorem axes_select (hn : R + R^2 / 2 ≤ n) (hnt : 2*t ≤ n)
    (X Y Z : Finset ℕ) (hx : X.card ≤ R) (hy : Y.card ≤ R) (hz : Z.card ≤ R)
    (hxl : ∀ i < t, i ∈ X) (hyl : ∀ i < t, i ∈ Y) (hzl : ∀ i < t, i ∈ Z)
    (hyh : ∃ i ∈ Y, n-t ≤ i) (hzh : ∃ i ∈ Z, n-t ≤ i) :
    ∃ q : ℕ, 2*t ≤ q ∧ q ≤ n-t ∧ q ∉ X ∧ ∀ i : Fin t, n-q+i.val ∉ Y ∧ n-q+i.val ∉ Z := by
  obtain ⟨ht,S,hs,hs'⟩ := axes_forbidden hnt Y hy hyl hyh
  obtain ⟨_,T,hu,hu'⟩ := axes_forbidden hnt Z hz hzl hzh
  have he : range t ⊆ X := fun i hi => hxl i (mem_range.mp hi)
  have hx' : (X \ range t).card ≤ R-t := by
    rw [card_sdiff he,card_range]
    omega
  have hlt : ((X \ range t) ∪ S ∪ T).card < (Icc (2*t) (n-t)).card := by
    rw [Nat.card_Icc]
    exact (card_union_le _ _).trans_lt ((add_le_add
      ((card_union_le _ _).trans (add_le_add hx' hs)) hu).trans_lt (axes_count ht hn))
  obtain ⟨q,hq,hq'⟩ := exists_mem_not_mem_of_card_lt_card hlt
  obtain ⟨hl,hh⟩ := mem_Icc.mp hq
  simp only [mem_union, mem_sdiff, mem_range, not_or] at hq'
  exact ⟨q,hl,hh,fun h => hq'.1.1 ⟨h,by omega⟩,
    fun i => ⟨fun h => hq'.1.2 (hs' q hl hh i h), fun h => hq'.2 (hu' q hl hh i h)⟩⟩

end TongWorld.ArithmeticCuts
