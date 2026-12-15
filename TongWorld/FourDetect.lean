import TongWorld.FourBank
import TongWorld.AxesValue
import Mathlib.Data.Finset.Sort

/-! # Rank four leaves a sixteen-row Koszul minor on eight labels -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix Four
variable {K : Type*} [Field K] {A B : Table 8 K}

private theorem label_four : ∀ a b c d : Fin 8, a < b → b < c → c < d →
    ∃ x ∈ labels, ∀ i : Fin 8, x.testBit i.val = true → i=a ∨ i=b ∨ i=c ∨ i=d := by
  decide +kernel

private theorem four_orders (h : (flat A).rank ≤ 4) :
    ∃ x ∈ labels, Contains (orders A) x := by
  classical
  let S := Finset.univ.filter (orders A)
  have hs : 4 ≤ S.card := by
    by_contra! hsmall
    have hdim := kernel_size (flat A)
    obtain ⟨i,hi,hne⟩ := pivot_many (P := LinearMap.ker (flat A).vecMulLinear)
      (by omega) (S.orderEmbOfFin rfl)
    have hi' : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have hr : i ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi'
    obtain ⟨j,rfl⟩ := hr
    exact hne j rfl
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hs
  let e := T.orderEmbOfFin hcard
  have hm (i) : orders A (e i) :=
    (Finset.mem_filter.mp (hT (T.orderEmbOfFin_mem hcard i))).2
  obtain ⟨x,hx,hx'⟩ := label_four (e 0) (e 1) (e 2) (e 3)
    (e.strictMono (by decide)) (e.strictMono (by decide)) (e.strictMono (by decide))
  refine ⟨x,hx,fun i hi => ?_⟩
  rcases hx' i hi with rfl|rfl|rfl|rfl
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact hm 3

/-- Only the three ranks of the first summand are needed. The other
summand has a square Koszul minor of size 16 in some cyclic ordering. -/
theorem four_detect (h : Splits A B)
    (ha : (flat A).rank ≤ 4) (hb : (flat (turn A)).rank ≤ 4)
    (hc : (flat (turn (turn A))).rank ≤ 4) :
    Detected 8 B ∨ Detected 8 (turn B) ∨ Detected 8 (turn (turn B)) := by
  obtain ⟨m,hm,hu|hu|hu⟩ := dispatch (four_orders ha) (four_orders hb) (four_orders hc)
  · exact .inl (chain_detect h (bank_certified hm) hu)
  · exact .inr (.inl (chain_detect h.turn (bank_certified hm) hu))
  · exact .inr (.inr (chain_detect h.turn.turn (bank_certified hm) hu))

end TongWorld.ArithmeticCuts.TriCut
