import TongWorld.TriPattern
import TongWorld.TriRows
import Mathlib.Data.Finset.Sort

/-! # Using kernel orders through sets of omitted positions -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix

variable {n R : ℕ} {K : Type*} [Field K] {A B : Table n K}

/-- Each increasing list of R omitted positions leaves a label intact. -/
def Avoids (n R : ℕ) (labels : List ℕ) : Prop :=
  ∀ e : Fin R ↪o Fin n, ∃ x ∈ labels, ∀ i, x.testBit (e i).val = false

private theorem label_of_avoids {labels : List ℕ} (hn : R ≤ n) (hs : Avoids n R labels)
    (ha : (flat A).rank ≤ R) : ∃ x ∈ labels, Contains (orders A) x := by
  classical
  let S := Finset.univ.filter (orders A)
  have hdim : n-R ≤ S.card := by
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
  have hc : Tᶜ.card = R := by
    rw [Finset.card_compl,Fintype.card_fin,hcard]
    omega
  let e := Tᶜ.orderEmbOfFin hc
  obtain ⟨x,hx,hbit⟩ := hs e
  refine ⟨x,hx,fun i hi => ?_⟩
  suffices hi' : i ∈ T from (Finset.mem_filter.mp (hT hi')).2
  by_contra hi'
  have hr : i ∈ Set.range e := by
    unfold e
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_compl.mpr hi'
  obtain ⟨j,rfl⟩ := hr
  exact Bool.false_ne_true ((hbit j).symm.trans hi)

/-- The list of templates only has to cover triples of mask labels
up to cyclic rotation. Each selected template supplies a full minor. -/
theorem masks_of_avoids {labels : List ℕ} {bank : List (ℕ × ℕ × ℕ)}
    (hn : R ≤ n) (hs : Avoids n R labels)
    (hc : RowsCover labels bank)
    (hk : ∀ m ∈ bank, MinorCert n n m)
    (h : Splits A B) (ha : (flat A).rank ≤ R) (hb : (flat (turn A)).rank ≤ R)
    (hd : (flat (turn (turn A))).rank ≤ R) :
    Detected n B ∨ Detected n (turn B) ∨ Detected n (turn (turn B)) := by
  obtain ⟨m,hm,hu|hu|hu⟩ := row_dispatch hc
    (label_of_avoids hn hs ha) (label_of_avoids hn hs hb) (label_of_avoids hn hs hd)
  · exact .inl (chain_detect h (hk m hm) hu)
  · exact .inr (.inl (chain_detect h.turn (hk m hm) hu))
  · exact .inr (.inr (chain_detect h.turn.turn (hk m hm) hu))

end TongWorld.ArithmeticCuts.TriCut
