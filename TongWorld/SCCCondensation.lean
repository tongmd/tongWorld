import TongWorld.GeneralGraphSelection

namespace TongWorld.TemporalSelection

variable {V : Type*} (E : V → V → Prop)

def Reaches := Relation.ReflTransGen E

def SameSCC (u v : V) : Prop := Reaches E u v ∧ Reaches E v u

def sccSetoid : Setoid V where
  r := SameSCC E
  iseqv := ⟨fun _ => ⟨.refl, .refl⟩, fun h => ⟨h.2, h.1⟩,
    fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

abbrev SCCQuotient := Quotient (sccSetoid E)

def CondensationLe : SCCQuotient E → SCCQuotient E → Prop :=
  Quotient.lift₂ (Reaches E) (fun _ _ _ _ (h : SameSCC E _ _) (k : SameSCC E _ _) =>
    propext ⟨fun r => h.2.trans (r.trans k.1), fun r => h.1.trans (r.trans k.2)⟩)

def CondensationLt (a b : SCCQuotient E) := CondensationLe E a b ∧ a ≠ b

theorem condensation_is_partial_order :
    Reflexive (CondensationLe E) ∧ (∀ ⦃a b⦄, CondensationLe E a b → CondensationLe E b a → a = b) ∧
      Transitive (CondensationLe E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    induction a using Quotient.inductionOn
    exact Relation.ReflTransGen.refl
  · intro a b
    induction a, b using Quotient.inductionOn₂
    exact fun h k => Quotient.sound ⟨h, k⟩
  · intro a b c
    induction a, b, c using Quotient.inductionOn₃
    exact Relation.ReflTransGen.trans

theorem condensation_strict_order :
    Irreflexive (CondensationLt E) ∧ Transitive (CondensationLt E) := by
  refine ⟨fun _ h => h.2 rfl, ?_⟩
  have h := condensation_is_partial_order E
  intro a b c hab hbc
  refine ⟨h.2.2 hab.1 hbc.1, fun e => hab.2 (h.2.1 hab.1 ?_)⟩
  exact e ▸ hbc.1

theorem condensation_acyclic : DAG (CondensationLt E) := by
  obtain ⟨hi, ht⟩ := condensation_strict_order E
  intro a ha
  have aux : ∀ {b}, Relation.TransGen (CondensationLt E) a b → CondensationLt E a b := by
    intro b hb
    induction hb with
    | single h => exact h
    | tail _ h ih => exact ht ih h
  exact hi a (aux ha)

theorem dag_iff_singleton_scc (hirr : Irreflexive E) :
    DAG E ↔ ∀ u v, SameSCC E u v → u = v := by
  constructor
  · intro h u v huv
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp huv.1 with he | he
    · exact he.symm
    · exact (h u (he.trans_left huv.2)).elim
  · intro h u hu
    have peel : ∀ {w}, Relation.TransGen E u w →
        ∃ v, Reaches E u v ∧ E v w := by
      intro w hw
      cases hw with
      | single he => exact ⟨u, .refl, he⟩
      | tail hv he => exact ⟨_, hv.to_reflTransGen, he⟩
    obtain ⟨v, huv, hvu⟩ := peel hu
    have e := h u v ⟨huv, Relation.ReflTransGen.single hvu⟩
    exact hirr u (e.symm ▸ hvu)

theorem inter_scc_edge_strict {u v : V} (h : E u v) (hn : ¬ SameSCC E u v) :
    CondensationLt E (Quotient.mk _ u) (Quotient.mk _ v) :=
  ⟨Relation.ReflTransGen.single h, fun he => hn (Quotient.exact he)⟩

end TongWorld.TemporalSelection
