import TongWorld.SevenBank
import TongWorld.AxesValue
import Mathlib.Data.Finset.Sort

/-! # Detecting a twelve-row Koszul minor on seven labels -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix Seven
variable {K : Type*} [Field K] {A B : Table 7 K}

private theorem label_seven : ∀ a b : Fin 7, a < b →
    ∃ x ∈ labels, ∀ i : Fin 7, x.testBit i.val = true → i=a ∨ i=b := by
  decide +kernel

private theorem seven_orders (h : (flat A).rank ≤ 5) :
    ∃ x ∈ labels, Contains (orders A) x := by
  classical
  let S := Finset.univ.filter (orders A)
  have hs : 2 ≤ S.card := by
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
  obtain ⟨x,hx,hx'⟩ := label_seven (e 0) (e 1) (e.strictMono (by decide))
  refine ⟨x,hx,fun i hi => ?_⟩
  rcases hx' i hi with rfl|rfl
  · exact hm 0
  · exact hm 1

private theorem last_zero (h : orders A 6) : A 6 0 0 = 0 := by
  obtain ⟨x,hx,hn,hle⟩ := h
  have hz : ∑ j, x j * A j 0 0 = 0 := congrFun hx (0,0)
  rw [Finset.sum_eq_single_of_mem 6 (Finset.mem_univ _)] at hz
  · exact (mul_eq_zero.mp hz).resolve_left hn
  · intro j _ hj
    rw [hle j (by omega), zero_mul]

private theorem no_both (h : Splits A B) (ha : orders A 6) (hb : orders B 6) : False := by
  have he := h 6 0 0
  rw [last_zero ha,last_zero hb,zero_add,if_pos (by decide)] at he
  exact zero_ne_one he

def LastPair (A : Table 7 K) : Prop :=
  (orders A 6 ∧ orders (turn A) 6) ∨ (orders (turn A) 6 ∧ orders (turn (turn A)) 6) ∨
    (orders (turn (turn A)) 6 ∧ orders A 6)

def SevenMinor (A : Table 7 K) : Prop :=
  Detected 6 A ∨ Detected 6 (turn A) ∨ Detected 6 (turn (turn A))

private theorem seven_side (h : Splits A B)
    (ha : (flat A).rank ≤ 5) (hb : (flat (turn A)).rank ≤ 5)
    (hc : (flat (turn (turn A))).rank ≤ 5) : LastPair A ∨ SevenMinor B := by
  obtain ⟨m,hm,hu⟩ := dispatch (seven_orders ha) (seven_orders hb) (seven_orders hc)
  by_cases he : m = paired
  · subst m
    left
    rcases hu with h|h|h
    · exact .inl ⟨h.1 6 (by decide),h.2.1 6 (by decide)⟩
    · exact .inr (.inl ⟨h.1 6 (by decide),h.2.1 6 (by decide)⟩)
    · exact .inr (.inr ⟨h.1 6 (by decide),h.2.1 6 (by decide)⟩)
  right
  rcases hu with hu|hu|hu
  · exact .inl (chain_detect h (bank_certified hm he) hu)
  · exact .inr (.inl (chain_detect h.turn (bank_certified hm he) hu))
  · exact .inr (.inr (chain_detect h.turn.turn (bank_certified hm he) hu))

/-- Both summands have at least two kernel pivots in each mode.
A failure of all the certificates forces the last coordinate into
two of the three kernels. Two such pairs necessarily intersect. -/
theorem seven_detect (h : Splits A B)
    (ha : (flat A).rank ≤ 5) (hb : (flat B).rank ≤ 5)
    (ha' : (flat (turn A)).rank ≤ 5) (hb' : (flat (turn B)).rank ≤ 5)
    (ha'' : (flat (turn (turn A))).rank ≤ 5) (hb'' : (flat (turn (turn B))).rank ≤ 5) :
    SevenMinor A ∨ SevenMinor B := by
  rcases seven_side h ha ha' ha'' with hx|hx
  · rcases seven_side h.flip hb hb' hb'' with hy|hy
    · have h₁ := no_both h
      have h₂ := no_both h.turn
      have h₃ := no_both h.turn.turn
      exfalso
      rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy
      · exact h₁ hx.1 hy.1
      · exact h₂ hx.2 hy.1
      · exact h₁ hx.1 hy.2
      · exact h₂ hx.1 hy.2
      · exact h₂ hx.1 hy.1
      · exact h₃ hx.2 hy.1
      · exact h₁ hx.2 hy.1
      · exact h₃ hx.1 hy.2
      · exact h₃ hx.1 hy.1
    · exact .inl hy
  · exact .inr hx

end TongWorld.ArithmeticCuts.TriCut
