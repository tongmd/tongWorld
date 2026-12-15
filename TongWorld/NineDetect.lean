import TongWorld.NineProfile
import TongWorld.NinePairs
import TongWorld.NineTriples

/-! # Complementary tests with fourteen and sixteen rows -/

namespace TongWorld.ArithmeticCuts.TriCut

variable {K : Type*} [Field K] {A B : Table 9 K}

private theorem nine_two : ∀ a b : Fin 9, a.val ≤ 4 → b ≠ a →
    ∃ x ∈ NinePairs.labels, ∀ i : Fin 9, x.testBit i.val = true → i=a ∨ i=b := by
  decide +kernel

private theorem nine_three : ∀ a b c : Fin 9, a.val ≤ 4 → b ≠ a → c ≠ a → c ≠ b →
    ∃ x ∈ NineTriples.labels, ∀ i : Fin 9, x.testBit i.val = true → i=a ∨ i=b ∨ i=c := by
  decide +kernel

private theorem nine_pairs (ha : (flat A).rank ≤ 7) (h : NineLow A) :
    ∃ x ∈ NinePairs.labels, Contains (orders A) x := by
  obtain ⟨a,hl,hp⟩ := h
  have hdim := kernel_size (flat A)
  obtain ⟨b,hb,hne⟩ := pivot_many (P := LinearMap.ker (flat A).vecMulLinear)
    (by omega) ![a]
  obtain ⟨x,hx,hx'⟩ := nine_two a b hl (hne 0)
  refine ⟨x,hx,fun i hi => ?_⟩
  rcases hx' i hi with rfl|rfl
  · exact hp
  · exact hb

private theorem nine_triples (ha : (flat A).rank ≤ 6) (h : NineLow A) :
    ∃ x ∈ NineTriples.labels, Contains (orders A) x := by
  obtain ⟨a,hl,hp⟩ := h
  have hdim := kernel_size (flat A)
  obtain ⟨b,hb,hne⟩ := pivot_many (P := LinearMap.ker (flat A).vecMulLinear)
    (by omega) ![a]
  obtain ⟨c,hc,hne'⟩ := pivot_many (P := LinearMap.ker (flat A).vecMulLinear)
    (by omega) ![a,b]
  obtain ⟨x,hx,hx'⟩ := nine_three a b c hl (hne 0) (hne' 0) (hne' 1)
  refine ⟨x,hx,fun i hi => ?_⟩
  rcases hx' i hi with rfl|rfl|rfl
  · exact hp
  · exact hb
  · exact hc

def NineMinor (r : ℕ) (T : Table 9 K) : Prop :=
  Detected r T ∨ Detected r (turn T) ∨ Detected r (turn (turn T))

/-- A split into summands of respective mode ranks at most six and
seven forces a Koszul minor beyond one of the two rank budgets. -/
theorem nine_detect (h : Splits A B)
    (ha : (flat A).rank ≤ 6) (hb : (flat B).rank ≤ 7)
    (ha' : (flat (turn A)).rank ≤ 6) (hb' : (flat (turn B)).rank ≤ 7)
    (ha'' : (flat (turn (turn A))).rank ≤ 6) (hb'' : (flat (turn (turn B))).rank ≤ 7) :
    NineMinor 7 A ∨ NineMinor 8 B := by
  rcases nine_profile h ha hb ha' hb' ha'' hb'' with hx|hx
  · right
    obtain ⟨m,hm,hu|hu|hu⟩ := mask_dispatch NineTriples.coverage
      (nine_triples ha hx.1) (nine_triples ha' hx.2.1) (nine_triples ha'' hx.2.2)
    · exact .inl (chain_detect h (NineTriples.verified hm) hu)
    · exact .inr (.inl (chain_detect h.turn (NineTriples.verified hm) hu))
    · exact .inr (.inr (chain_detect h.turn.turn (NineTriples.verified hm) hu))
  · left
    obtain ⟨m,hm,hu|hu|hu⟩ := mask_dispatch NinePairs.coverage
      (nine_pairs hb hx.1) (nine_pairs hb' hx.2.1) (nine_pairs hb'' hx.2.2)
    · exact .inl (chain_detect h.flip (NinePairs.verified hm) hu)
    · exact .inr (.inl (chain_detect h.flip.turn (NinePairs.verified hm) hu))
    · exact .inr (.inr (chain_detect h.flip.turn.turn (NinePairs.verified hm) hu))

end TongWorld.ArithmeticCuts.TriCut
