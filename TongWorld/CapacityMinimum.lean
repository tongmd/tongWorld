import TongWorld.CapacityReduction
import TongWorld.ShortBudget
import TongWorld.TensorChoice
import TongWorld.ManyDiagonal

/-! # A finite arithmetic formula at every precision for arbitrary moduli -/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- Sufficient number of independent cuts. The first bound is uniform
in the rank deficit and the second can be smaller for small deficits. -/
def sufficientCuts (m s : ℕ) : ℕ := min ((3*m-2)^2) (max ((m-2)^2) (4*s))

/-- The first signed denominator and the passing candidates up to 3m−2
are the entire search list. -/
def capacityMinimum (I : Type*) [Fintype I] (s R m : ℕ) (ε : ℝ) (restrict : Bool) : ℕ :=
  sInf {d : ℕ | d = roundedBudget m s (Fintype.card I) ε false ∨
    (0 < d ∧ d ≤ 3*m-2 ∧ (restrict = true → Nat.Coprime d m) ∧ CapacityTest I R m d ε)}

variable {V I J : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] [Fintype J] {s R m : ℕ} {ε : ℝ}

theorem capacity_minimum (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j)) (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m)
    (hk : sufficientCuts m s ≤ Fintype.card J)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → ∀ j, (tabulate (C j) Z).rank ≤ R)
    (he : 0 < ε) (restrict : Bool) :
    tensorMinimum (supportTensor e) P m ε restrict = capacityMinimum I s R m ε restrict := by
  have hk' : Fintype.card (Fin 2) ≤ Fintype.card J := by
    rw [Fintype.card_fin]
    refine le_trans ?_ hk
    apply le_min
    · exact le_trans (by decide : 2 ≤ 4^2) (Nat.pow_le_pow_left (by omega : 4 ≤ 3*m-2) 2)
    · exact le_trans (by omega : 2 ≤ 4*s) (le_max_right _ _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hk'
  let D := tensorMinimum (supportTensor e) P m ε restrict
  let b := roundedBudget m s (Fintype.card I) ε false
  let S := {d : ℕ | d = b ∨ (0 < d ∧ d ≤ 3*m-2 ∧
    (restrict = true → Nat.Coprime d m) ∧ CapacityTest I R m d ε)}
  have hmem : b ∈ S := Or.inl rfl
  obtain ⟨⟨hf,hcop⟩,_,hle⟩ := tensor_budget_bounds e _ (hc (f 0)) hn hs hr hm P hp
    (fun Z h => hz Z h _) he restrict
  rw [← hn] at hle
  change D ≤ b at hle
  change D = sInf S
  refine le_antisymm ?_ (Nat.sInf_le (show D ∈ S from ?_))
  · have hmin : sInf S ∈ S := Nat.sInf_mem ⟨b,hmem⟩
    rcases hmin with h | ⟨hd,_,hc',c,_,hcap,herr⟩
    · exact hle.trans_eq h.symm
    obtain ⟨hd',B,G,Z,E,hZ,ha,h,hE⟩ := clean_upper e (by omega : R ≤ Fintype.card I)
      hm hd c hcap herr
    unfold D tensorMinimum
    exact Nat.sInf_le ⟨⟨hd',B,G,Z,E,hp Z hZ,ha,h,hE⟩,hc'⟩
  rcases hle.eq_or_lt with h | hlt
  · exact Or.inl h
  have hshort := short_candidate e _ _ (hc (f 0)) (hi _ (f 1) (f.injective.ne (by decide)))
    hn hs hr hm P hp (fun Z h => hz Z h _) (fun Z h => hz Z h _) he hlt hf
  refine Or.inr ⟨hf.1,hshort,hcop,capacity_necessary e C hc hi hm hf.1 ?_ P hz hf⟩
  rcases min_le_iff.mp hk with h | h
  · exact Or.inl ((Nat.pow_le_pow_left hshort 2).trans h)
  obtain ⟨hsmall,hfour⟩ := max_le_iff.mp h
  rcases short_energy hm hs (by omega) he hlt with hsmall' | henergy
  · exact Or.inl ((Nat.pow_le_pow_left hsmall' 2).trans hsmall)
  exact Or.inr (henergy.trans_le (by exact_mod_cast hfour))

theorem diagonal_capacity_minimum (J : Type*) [Fintype J]
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m)
    (hk : sufficientCuts m s ≤ 2^Fintype.card J-1) (he : 0 < ε) (restrict : Bool) :
    let T := supportTensor (manyDiagonalWords I J)
    let a := capacityMinimum I s R m ε restrict
    tensorMinimum T (CPBound R) m ε restrict = a ∧ tensorMinimum T (EveryCut R) m ε restrict = a := by
  have hcard : sufficientCuts m s ≤ Fintype.card (ManyParts J) := by rwa [many_parts_card]
  have h := capacity_minimum (ε := ε) (manyDiagonalWords I J) manyPartCut
    (many_part_separates I) (many_part_independent I) hn hs hr hm hcard
  exact ⟨h _ (fun _ hp => hp) (fun _ hp _ => cp_every_cut hp _) he restrict,
    h _ (fun _ hp => cp_every_cut hp) (fun _ hp _ => hp _) he restrict⟩

end TongWorld.ArithmeticCuts
end
