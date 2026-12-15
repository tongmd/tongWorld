import TongWorld.CutSum
import TongWorld.ManyDiagonal
import TongWorld.SplicePad

/-! # Independent singleton cuts with freely assigned coordinates

An embedding assigns each family index its own coordinate. The assignment
can include every coordinate, since the witness outside two distinct cuts
may depend on the pair of cuts.
-/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {J L : Type*} {s : ℕ}

def groupCut (f : J ↪ Option L) (j : J) : Option L → Prop := (· = f j)

private theorem other_coordinate [Nonempty L] (v : Option L) : ∃ w, w ≠ v := by
  cases v with
  | none => exact ⟨some (Classical.arbitrary L), by simp⟩
  | some _ => exact ⟨none, by simp⟩

theorem group_family_separates [Nonempty L] (I : Type*) (f : J ↪ Option L) (j : J) :
    Separates (manyDiagonalWords I L) (groupCut f j) := by
  obtain ⟨v,hv⟩ := other_coordinate (f j)
  exact ⟨fun _ _ h => congrFun h ⟨f j,rfl⟩, fun _ _ h => congrFun h ⟨v,hv⟩⟩

/-- A third coordinate records the outside label for both singleton cuts. -/
theorem group_family_independent [Fintype L] (I : Type*) (f : J ↪ Option L)
    (h : 2 ≤ Fintype.card L) (i j : J) (hne : i ≠ j) :
    IndependentBlock (manyDiagonalWords I L) (groupCut f i) (groupCut f j) := by
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have hij := f.injective.ne hne
  have hcard : ({f i, f j} : Finset (Option L)).card < (Finset.univ : Finset (Option L)).card := by
    rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_option]
    omega
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_not_mem_of_card_lt_card hcard
  have hvi : v ≠ f i := fun he => hv (by simp [he])
  have hvj : v ≠ f j := fun he => hv (by simp [he])
  refine ⟨group_family_separates I f j,?_⟩
  intro a b c d he
  have hbd : b = d := by
    simpa [splice, Equiv.piEquivPiSubtypeProd, manyDiagonalWords, groupCut, hvi, hvj]
      using congrFun he v
  have had : a = d := by
    simpa [splice, Equiv.piEquivPiSubtypeProd, manyDiagonalWords, groupCut, hij]
      using congrFun he (f i)
  exact had.trans hbd.symm

variable (f : J ↪ Option L)

def groupWords (g : J × Fin s) :
    Fin 3 ↪ Entries (fun _ : Option L => (J × Fin s) × Fin 3) :=
  ⟨fun i _ => (g,i),fun _ _ h => congrArg Prod.snd (congrFun h (f g.1))⟩

theorem group_separates [Nonempty L] (g : J × Fin s) (j : J) :
    Separates (groupWords f g) (groupCut f j) := by
  obtain ⟨v,hv⟩ := other_coordinate (f j)
  exact ⟨fun _ _ h => congrArg Prod.snd (congrFun h ⟨f j,rfl⟩),
    fun _ _ h => congrArg Prod.snd (congrFun h ⟨v,hv⟩)⟩

/-- Every coordinate records the group of a spliced word. -/
theorem group_disjoint {g g' : J × Fin s} (hg : g ≠ g') :
    Disjoint (Set.range (splice (groupWords f g) (groupCut f g.1)))
      (Set.range (splice (groupWords f g') (groupCut f g'.1))) := by
  have label (a : J × Fin s) (p : Fin 3 × Fin 3) :
      (splice (groupWords f a) (groupCut f a.1) p none).1 = a := by
    by_cases he : none = f a.1 <;>
      simp [splice, groupWords, groupCut, Equiv.piEquivPiSubtypeProd, he]
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨q,h⟩
  apply hg
  exact (label g p).symm.trans ((congrArg Prod.fst (congrFun h.symm none)).trans (label g' q))

/-- Splitting the label alphabet into triples partitions the diagonal. -/
theorem group_support [Fintype J]
    (x : Entries (fun _ : Option L => (J × Fin s) × Fin 3)) :
    (∑ g : J × Fin s, supportTensor (groupWords f g) x) =
      supportTensor (manyDiagonalWords ((J × Fin s) × Fin 3) L) x := by
  let e := manyDiagonalWords ((J × Fin s) × Fin 3) L
  by_cases hx : x ∈ Set.range e
  · obtain ⟨⟨g,i⟩,rfl⟩ := hx
    rw [Finset.sum_eq_single g]
    · have hmem : e (g,i) ∈ Set.range (groupWords f g) := ⟨i,rfl⟩
      exact (if_pos hmem).trans (if_pos (Set.mem_range_self (f := e) (g,i))).symm
    · intro g' _ hne
      apply if_neg
      rintro ⟨k,hk⟩
      exact hne (congrArg Prod.fst (congrFun hk none))
    · simp
  · change _ = supportTensor e x
    rw [supportTensor,if_neg hx]
    apply Finset.sum_eq_zero
    intro g _
    apply if_neg
    rintro ⟨i,hi⟩
    exact hx ⟨(g,i),hi⟩

theorem rank_bound_inst {U V : Type*} {Z : Matrix U V ℝ} {r : ℕ}
    {F G : Fintype V} (h : @Matrix.rank _ _ _ F _ Z ≤ r) :
    @Matrix.rank _ _ _ G _ Z ≤ r := by
  have he : F = G := Subsingleton.elim _ _
  subst G
  exact h

variable [Fintype J] [DecidableEq J] [Fintype L] [Nonempty L]

/-- On its own cut each group uses at most two dimensions. On a different
singleton cut there are at most three occupied rows. -/
theorem group_rank (g : J × Fin s) (j : J)
    (Z : Matrix (Fin 3) (Fin 3) ℝ) (hz : Z.rank ≤ 2) :
    (tabulate (groupCut f j) (padSplice (groupWords f g) (groupCut f g.1) Z)).rank ≤
      if g.1 = j then 2 else 3 := by
  by_cases he : g.1 = j
  · subst j
    rw [if_pos rfl]
    exact rank_bound_inst ((pad_splice_rank (groupWords f g) (groupCut f g.1)
      (group_separates f g g.1) Z).trans hz)
  rw [if_neg he]
  let r (i : Fin 3) : Side (fun _ : Option L => (J × Fin s) × Fin 3) (groupCut f j) :=
    fun _ => (g,i)
  refine rank_bound_inst (le_trans (row_image_bound (groupCut f j)
    (padSplice (groupWords f g) (groupCut f g.1) Z) r ?_) (by simp))
  intro x hx
  have hmem : x ∈ Set.range (splice (groupWords f g) (groupCut f g.1)) :=
    Classical.byContradiction (fun h =>
      hx (pad_splice_out (groupWords f g) (groupCut f g.1) Z x h))
  obtain ⟨⟨i,k⟩,rfl⟩ := hmem
  refine ⟨k,?_⟩
  funext v
  have hv : v.val = f j := v.property
  simp [splice,groupWords,groupCut,Equiv.piEquivPiSubtypeProd,r,hv,Ne.symm he]

/-- Every assigned coordinate saves one rank in each of its s triples. -/
theorem group_sum_rank (j : J) (Z : Matrix (Fin 3) (Fin 3) ℝ) (hz : Z.rank ≤ 2) :
    (tabulate (groupCut f j) (fun x => ∑ g : J × Fin s,
        padSplice (groupWords f g) (groupCut f g.1) Z x)).rank + s ≤
      3 * Fintype.card J * s := by
  rw [← sum_slot_budget j s]
  exact Nat.add_le_add_right (rank_bound_inst (tabulate_sum_rank (groupCut f j)
    (fun g : J × Fin s => padSplice (groupWords f g) (groupCut f g.1) Z)
    (fun g => if g.1 = j then 2 else 3)
    (fun g => rank_bound_inst (group_rank f g j Z hz)))) s

end TongWorld.ArithmeticCuts
