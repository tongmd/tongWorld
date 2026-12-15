import TongWorld.TriPattern
import Mathlib.Data.Finset.Sort

/-! # Testing all four omissions in the pivot set -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix

variable {n : ℕ} {K : Type*} [Field K] {A B : Table n K}

/-- A list of masks suffices if a mask survives the exclusion of any
four positions. The masks may have different numbers of set bits. -/
def AvoidsFour (n : ℕ) (labels : List ℕ) : Prop :=
  ∀ a b : Fin n, a < b → ∀ c : Fin n, b < c → ∀ d : Fin n, c < d →
    ∃ x ∈ labels, x.testBit a.val = false ∧ x.testBit b.val = false ∧
      x.testBit c.val = false ∧ x.testBit d.val = false

private theorem four_contains {labels : List ℕ} (hn : 4 ≤ n) (hs : AvoidsFour n labels)
    (ha : (flat A).rank ≤ 4) : ∃ x ∈ labels, Contains (orders A) x := by
  classical
  let S := Finset.univ.filter (orders A)
  have hdim : n-4 ≤ S.card := by
    by_contra! hsmall
    have h := kernel_size (flat A)
    obtain ⟨i,hi,hne⟩ := pivot_many (P := LinearMap.ker (flat A).vecMulLinear)
      (by omega) (S.orderEmbOfFin rfl)
    have hi' : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have hr : i ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi'
    obtain ⟨j,rfl⟩ := hr
    exact hne j rfl
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hdim
  have hc : Tᶜ.card = 4 := by
    rw [Finset.card_compl,Fintype.card_fin,hcard]
    omega
  let e := Tᶜ.orderEmbOfFin hc
  obtain ⟨x,hx,h₀,h₁,h₂,h₃⟩ := hs (e 0) (e 1) (e.strictMono (by decide)) (e 2)
    (e.strictMono (by decide)) (e 3) (e.strictMono (by decide))
  refine ⟨x,hx,fun i hi => ?_⟩
  suffices hi' : i ∈ T from (Finset.mem_filter.mp (hT hi')).2
  by_contra hi'
  have hr : i ∈ Set.range e := by
    unfold e
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_compl.mpr hi'
  obtain ⟨j,rfl⟩ := hr
  fin_cases j <;> simp_all

/-- The list of templates only has to cover triples of mask labels
up to cyclic rotation. Each selected template supplies a full minor. -/
theorem four_masks {labels : List ℕ} {bank : List (ℕ × ℕ × ℕ)}
    (hn : 4 ≤ n) (hs : AvoidsFour n labels)
    (hc : coverBits labels bank = 2^(labels.length*(labels.length*labels.length))-1)
    (hk : ∀ m ∈ bank, MinorCert n n m)
    (h : Splits A B) (ha : (flat A).rank ≤ 4) (hb : (flat (turn A)).rank ≤ 4)
    (hd : (flat (turn (turn A))).rank ≤ 4) :
    Detected n B ∨ Detected n (turn B) ∨ Detected n (turn (turn B)) := by
  obtain ⟨m,hm,hu|hu|hu⟩ := mask_dispatch hc
    (four_contains hn hs ha) (four_contains hn hs hb) (four_contains hn hs hd)
  · exact .inl (chain_detect h (hk m hm) hu)
  · exact .inr (.inl (chain_detect h.turn (hk m hm) hu))
  · exact .inr (.inr (chain_detect h.turn.turn (hk m hm) hu))

end TongWorld.ArithmeticCuts.TriCut
