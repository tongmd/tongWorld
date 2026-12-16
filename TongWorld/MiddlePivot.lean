import TongWorld.PencilPair
import TongWorld.TriOrder
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-! # Leading positions of vectors and missing positions in the last coordinates -/

namespace TongWorld.ArithmeticCuts.Pencil
open TriCut Module

variable {n t u : ℕ} {K : Type*} [Field K] {S : Submodule K (V n K)} {i : Fin n}

open scoped Classical in
noncomputable def pivots (S : Submodule K (V n K)) : Finset (Fin n) :=
  Finset.univ.filter (Pivot S)

open scoped Classical in
noncomputable def topMissing (S : Submodule K (V n K)) (u : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => n-u ≤ i.val ∧ ¬ Pivot S i

theorem mem_pivots : i ∈ pivots S ↔ Pivot S i := by
  classical
  simp only [pivots, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_topMissing : i ∈ topMissing S u ↔ n-u ≤ i.val ∧ ¬ Pivot S i := by
  classical
  simp only [topMissing, Finset.mem_filter, Finset.mem_univ, true_and]

theorem pivots_rank (S : Submodule K (V n K)) : finrank K S ≤ (pivots S).card := by
  by_contra! hsmall
  obtain ⟨i,hi,hne⟩ := pivot_many (P:=S) hsmall ((pivots S).orderEmbOfFin rfl)
  have hr : i ∈ Set.range ((pivots S).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact mem_pivots.mpr hi
  obtain ⟨j,rfl⟩ := hr
  exact hne j rfl

theorem pivot_order : Pivot S i ↔ ∃ x ∈ S, AtOrder x i.val := by
  constructor
  · rintro ⟨x,hx,hi,h⟩
    exact ⟨x,hx,fun j hj => h j hj,i,rfl,hi⟩
  · rintro ⟨x,hx,h,j,hj,hne⟩
    have he : j = i := Fin.ext hj
    subst j
    exact ⟨x,hx,hne,fun k hk => h k hk⟩

theorem topMissing_rank (ht : t ≤ n) (hs : S ≤ tail n K t) :
    (topMissing S (n-t)).card + finrank K S ≤ n-t := by
  have hd : Disjoint (topMissing S (n-t)) (pivots S) := by
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      (mem_topMissing.mp hi).2 (mem_pivots.mp hj)
  have hsub : ((topMissing S (n-t) ∪ pivots S).image Fin.val) ⊆ Finset.Ico t n := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_Ico.mpr ⟨?_,i.isLt⟩
    rcases Finset.mem_union.mp hi with he|he
    · have h := (mem_topMissing.mp he).1
      omega
    · obtain ⟨x,hx,hn,_⟩ := mem_pivots.mp he
      exact le_of_not_gt fun h => hn (hs hx i h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_union_of_disjoint hd,
    Nat.card_Ico] at hc
  exact (Nat.add_le_add_left (pivots_rank S) _).trans hc

end TongWorld.ArithmeticCuts.Pencil
