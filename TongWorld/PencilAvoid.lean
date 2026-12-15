import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Finset.Card

/-! # Avoiding two finite families of subspaces -/

namespace TongWorld.ArithmeticCuts.Pencil
open Finset Module

variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W]

/-- The dimension of an inverse image, including the whole kernel. -/
theorem preimage_rank (L : U →ₗ[K] W) (Y : Submodule K W) :
    finrank K (Y.comap L) = finrank K (LinearMap.range L ⊓ Y : Submodule K W) +
      finrank K (LinearMap.ker L) := by
  let P := Y.comap L
  have h := (L.domRestrict P).finrank_range_add_finrank_ker
  have hp : LinearMap.ker L ≤ P := by
    intro x hx
    change L x ∈ Y
    rw [LinearMap.mem_ker.mp hx]
    exact Y.zero_mem
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq P,Submodule.map_comap_eq,Submodule.map_comap_eq,
    Submodule.range_subtype,
    inf_eq_right.mpr hp] at h
  exact h.symm

omit [FiniteDimensional K U]

open scoped Classical in
private theorem count_subspace [Fintype K] [Fintype U] (P : Submodule K U) :
    (univ.filter (fun g : U => g ∈ P)).card = Fintype.card K ^ finrank K P := by
  rw [← Fintype.card_subtype]
  exact Module.card_eq_pow_finrank (K:=K) (V:=P)

variable {R d : ℕ} [Fintype K] [Fintype U]

open scoped Classical in
private theorem count_bad (X : Submodule K U) (hX : finrank K X ≤ d)
    (F : U → Submodule K W) [Fintype W] (test : U → Prop) (h0 : ¬ test 0)
    (hd : ∀ x, test x → finrank K (F x) ≤ R-1) :
    ∃ S : Finset W, S.card < Fintype.card K ^ d * Fintype.card K ^ (R-1) ∧
      ∀ g, g ∉ S → ∀ x ∈ X, test x → g ∉ F x := by
  let T := univ.filter (fun x : U => x ∈ X ∧ test x)
  have hlt : T.card < Fintype.card K ^ d := by
    have hsub : T ⊂ univ.filter (fun x : U => x ∈ X) := by
      refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩,?_⟩
      intro hh
      exact h0 (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ _,X.zero_mem⟩))).2.2
    refine (card_lt_card hsub).trans_le ?_
    rw [count_subspace]
    exact Nat.pow_le_pow_right Fintype.card_pos hX
  let D := fun x => univ.filter (fun g : W => g ∈ F x)
  refine ⟨T.biUnion D,?_,?_⟩
  · refine (card_biUnion_le_card_mul T D (Fintype.card K ^ (R-1)) ?_).trans_lt
      (Nat.mul_lt_mul_of_pos_right hlt (pow_pos Fintype.card_pos _))
    intro x hx
    unfold D
    rw [count_subspace]
    exact Nat.pow_le_pow_right Fintype.card_pos (hd x (mem_filter.mp hx).2.2)
  · exact fun g hg x hx ht h => hg (mem_biUnion.mpr
      ⟨x,mem_filter.mpr ⟨mem_univ _,hx,ht⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

/-- Each family has fewer than q^d members and each forbidden subspace
has dimension at most R−1. Strict counting includes the binary field. -/
theorem avoid_two [Fintype W] (hR : 0 < R) (A : Submodule K W) (ha : d+R ≤ finrank K A)
    (X Y : Submodule K U) (hx : finrank K X ≤ d) (hy : finrank K Y ≤ d)
    (F G : U → Submodule K W) (test : U → Prop) (h0 : ¬ test 0)
    (hf : ∀ x, test x → finrank K (F x) ≤ R-1)
    (hg : ∀ y, test y → finrank K (G y) ≤ R-1) :
    ∃ g ∈ A, (∀ x ∈ X, test x → g ∉ F x) ∧ (∀ y ∈ Y, test y → g ∉ G y) := by
  classical
  obtain ⟨S,hs,hS⟩ := count_bad X hx F test h0 hf
  obtain ⟨T,ht,hT⟩ := count_bad Y hy G test h0 hg
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hd : 2 * (q^d * q^(R-1)) ≤ q^(d+R) := by
    refine (Nat.mul_le_mul_right _ hq).trans ?_
    rw [← pow_add,← pow_succ',show d+(R-1)+1=d+R by omega]
  have hlt : (S ∪ T).card < (univ.filter (fun g : W => g ∈ A)).card := by
    rw [count_subspace]
    refine (card_union_le _ _).trans_lt ((Nat.add_lt_add hs ht).trans_le ?_)
    rw [← two_mul]
    exact hd.trans (Nat.pow_le_pow_right Fintype.card_pos ha)
  obtain ⟨g,hg,hg'⟩ := exists_mem_not_mem_of_card_lt_card hlt
  exact ⟨g,(mem_filter.mp hg).2,hS g (fun h => hg' (mem_union_left _ h)),
    hT g (fun h => hg' (mem_union_right _ h))⟩

end TongWorld.ArithmeticCuts.Pencil
