import TongWorld.TensorRounding

/-! # Independent cuts of the repeated-label diagonal

Reserve one coordinate outside every cut. Each nonempty subset of the
remaining coordinates gives a separate identity block.
-/

namespace TongWorld.ArithmeticCuts

/-- Every label appears in all coordinates, including the reserved one. -/
def manyDiagonalWords (I J : Type*) : I ↪ Entries (fun _ : Option J => I) :=
  ⟨fun i _ => i,fun _ _ h => congrFun h none⟩

private theorem option_separates (I : Type*) {J : Type*} {C : Option J → Prop}
    (hc : ∃ v, C v) (h0 : ¬ C none) : Separates (manyDiagonalWords I J) C := by
  obtain ⟨v,hv⟩ := hc
  exact ⟨fun _ _ h => congrFun h ⟨v,hv⟩,fun _ _ h => congrFun h ⟨none,h0⟩⟩

private theorem option_independent (I : Type*) {J : Type*} {C D : Option J → Prop}
    (hc : ∃ v, C v) (hc0 : ¬ C none) (hd : ∃ v, D v) (hd0 : ¬ D none)
    (hne : C ≠ D) : IndependentBlock (manyDiagonalWords I J) C D := by
  refine ⟨option_separates I hd hd0,?_⟩
  intro i j k l h
  have hj : j = l := by
    simpa [splice,Equiv.piEquivPiSubtypeProd,manyDiagonalWords,hc0,hd0] using congrFun h none
  subst l
  by_contra hij
  have hsub (v : Option J) (hv : C v) : D v := by
    by_contra hnv
    apply hij
    simpa [splice,Equiv.piEquivPiSubtypeProd,manyDiagonalWords,hv,hnv] using congrFun h v
  obtain ⟨w,hw⟩ := hc
  have hik : i = k := by
    simpa [splice,Equiv.piEquivPiSubtypeProd,manyDiagonalWords,hw,hsub w hw] using congrFun h w
  subst k
  apply hne
  funext v
  apply propext
  refine ⟨hsub v,?_⟩
  intro hv
  by_contra hnv
  apply hij
  simpa [splice,Equiv.piEquivPiSubtypeProd,manyDiagonalWords,hv,hnv] using (congrFun h v).symm

theorem many_diagonal_separates (I : Type*) {J : Type*} (j : J) :
    Separates (manyDiagonalWords I J) (· = some j) :=
  option_separates I ⟨some j,rfl⟩ (by simp)

theorem many_diagonal_independent (I : Type*) {J : Type*} (a b : J) (hab : a ≠ b) :
    IndependentBlock (manyDiagonalWords I J) (· = some a) (· = some b) := by
  refine option_independent I ⟨some a,rfl⟩ (by simp) ⟨some b,rfl⟩ (by simp) ?_
  intro h
  exact hab (Option.some.inj (Eq.mp (congrFun h (some a)) rfl))

/-- Nonempty subsets of the unreserved coordinates. -/
abbrev ManyParts (J : Type*) := {S : Finset J // S.Nonempty}

def manyPartCut {J : Type*} (S : ManyParts J) : Option J → Prop
  | none => False
  | some j => j ∈ S.val

theorem many_part_separates (I : Type*) {J : Type*} (S : ManyParts J) :
    Separates (manyDiagonalWords I J) (manyPartCut S) := by
  obtain ⟨j,hj⟩ := S.property
  exact option_separates I ⟨some j,hj⟩ (by simp [manyPartCut])

theorem many_part_independent (I : Type*) {J : Type*} (S T : ManyParts J) (hne : S ≠ T) :
    IndependentBlock (manyDiagonalWords I J) (manyPartCut S) (manyPartCut T) := by
  obtain ⟨a,ha⟩ := S.property
  obtain ⟨b,hb⟩ := T.property
  refine option_independent I ⟨some a,ha⟩ (by simp [manyPartCut])
    ⟨some b,hb⟩ (by simp [manyPartCut]) ?_
  intro h
  apply hne
  apply Subtype.ext
  ext j
  exact Iff.of_eq (congrFun h (some j))

theorem many_parts_card (J : Type*) [Fintype J] :
    Fintype.card (ManyParts J) = 2 ^ Fintype.card J - 1 := by
  classical
  let f : ManyParts J ≃ {S : Finset J // ¬ S = ∅} :=
    Equiv.subtypeEquivRight (fun _ => Finset.nonempty_iff_ne_empty)
  rw [Fintype.card_congr f,Fintype.card_subtype_compl (fun S : Finset J => S = ∅),
    Fintype.card_subtype_eq,Fintype.card_finset]

end TongWorld.ArithmeticCuts
