import TongWorld.CutReplication

/-! # One arithmetic approximation tested on multiple tensor cuts

A target is the indicator of a finite list of distinct assignments.
A cut separates the list when either side alone recovers its index.
The real output, correction and error are chosen once for the whole array.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical

variable {V I : Type*} {A : V → Type*}

abbrev Entries (A : V → Type*) := (v : V) → A v
abbrev Side (A : V → Type*) (C : V → Prop) := ∀ v : {v // C v}, A v

def tabulate (C : V → Prop) (Z : Entries A → ℝ) :
    Matrix (Side A C) (Side A (fun v => ¬C v)) ℝ :=
  Matrix.of fun u v => Z ((Equiv.piEquivPiSubtypeProd C A).symm (u,v))

def supportTensor (e : I ↪ Entries A) (x : Entries A) : ℝ :=
  if x ∈ Set.range e then 1 else 0

def Separates (e : I ↪ Entries A) (C : V → Prop) : Prop :=
  Function.Injective (fun i => ((Equiv.piEquivPiSubtypeProd C A) (e i)).1) ∧
  Function.Injective (fun i => ((Equiv.piEquivPiSubtypeProd C A) (e i)).2)

variable [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    {R m d : ℕ} {ε : ℝ}

def CPBound (R : ℕ) (Z : Entries A → ℝ) : Prop :=
  ∃ (a : Fin R → ℝ) (u : Fin R → (v : V) → A v → ℝ),
    ∀ x, Z x = ∑ r, a r * ∏ v, u r v (x v)

def EveryCut (R : ℕ) (Z : Entries A → ℝ) : Prop :=
  ∀ C : V → Prop, (tabulate C Z).rank ≤ R

def TensorFeasible (T : Entries A → ℝ) (P : (Entries A → ℝ) → Prop)
    (m d : ℕ) (ε : ℝ) : Prop :=
  0 < d ∧ ∃ (B G : Entries A → ℤ) (Z E : Entries A → ℝ), P Z ∧
    (∀ x, Z x = (B x:ℝ) / d) ∧
    (∀ x, Z x + (m:ℝ)*G x + E x = T x) ∧
    (∑ x, E x ^ 2) ≤ ε^2 * ∑ x, T x ^ 2

def tensorMinimum (T : Entries A → ℝ) (P : (Entries A → ℝ) → Prop)
    (m : ℕ) (ε : ℝ) (restrict : Bool) : ℕ :=
  sInf {d | TensorFeasible T P m d ε ∧ (restrict = true → Nat.Coprime d m)}

theorem cp_every_cut {Z : Entries A → ℝ} (hz : CPBound R Z) : EveryCut R Z := by
  obtain ⟨a,u,hz⟩ := hz
  intro C
  let L : Matrix (Side A C) (Fin R) ℝ :=
    Matrix.of fun x r => a r * ∏ v : {v // C v}, u r v.val (x v)
  let B : Matrix (Fin R) (Side A (fun v => ¬ C v)) ℝ :=
    Matrix.of fun r y => ∏ v : {v // ¬C v}, u r v.val (y v)
  have he : tabulate C Z = L * B := by
    ext x y
    rw [tabulate,Matrix.of_apply,hz,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Fintype.prod_subtype_mul_prod_subtype C]
    simp only [L,B,Matrix.of_apply,mul_assoc]
    congr 2
    · exact Finset.prod_congr rfl fun v _ => by simp [v.property]
    · exact Finset.prod_congr rfl fun v _ => by simp [v.property]
  rw [he]
  exact (rank_mul_le_left L B).trans ((rank_le_card_width L).trans (by simp))

theorem tensor_on_cut {T Z E : Entries A → ℝ} (C : V → Prop)
    (B G : Entries A → ℤ) (hd : 0 < d) (hz : (tabulate C Z).rank ≤ R)
    (ha : ∀ x, Z x = (B x:ℝ) / d) (h : ∀ x, Z x + (m:ℝ)*G x + E x = T x)
    (he : (∑ x, E x ^ 2) ≤ ε^2 * ∑ x, T x ^ 2) :
    CutFeasible (tabulate C T) m R d ε := by
  let f := (Equiv.piEquivPiSubtypeProd C A).symm
  refine ⟨hd,Matrix.of (fun x y => B (f (x,y))),Matrix.of (fun x y => G (f (x,y))),
    tabulate C Z,tabulate C E,hz,fun x y => ha (f (x,y)),fun x y => h (f (x,y)),?_⟩
  have heq (D : Entries A → ℝ) :
      (∑ x, ∑ y, (tabulate C D x y)^2) = ∑ i, D i ^ 2 := by
    have he' := f.sum_comp (fun i => D i ^ 2)
    rw [Fintype.sum_prod_type] at he'
    exact he'
  rwa [heq,heq]

theorem separating_cut_identity [Nonempty I] (e : I ↪ Entries A) (C : V → Prop) (hs : Separates e C) :
    CutFeasible (tabulate C (supportTensor e)) m R d ε ↔
      CutFeasible (1 : Matrix I I ℝ) m R d ε := by
  let F := Equiv.piEquivPiSubtypeProd C A
  let r : Unit × I ↪ Side A C :=
    ⟨fun p => (F (e p.2)).1, fun _ _ h => Prod.ext (Subsingleton.elim _ _) (hs.1 h)⟩
  let c : Unit × I ↪ Side A (fun v => ¬C v) :=
    ⟨fun p => (F (e p.2)).2, fun _ _ h => Prod.ext (Subsingleton.elim _ _) (hs.2 h)⟩
  apply identity_blocks_feasible r c
  · intro a b i j
    have hmem : F.symm (r (a,i),c (b,j)) ∈ Set.range e ↔ i = j := by
      constructor
      · rintro ⟨k,hk⟩
        have hh := (F.apply_eq_iff_eq_symm_apply).mpr hk
        have h1 := congrArg Prod.fst hh
        have h2 := congrArg Prod.snd hh
        have hi : k = i := hs.1 h1
        have hj : k = j := hs.2 h2
        exact hi.symm.trans hj
      · rintro rfl
        exact ⟨i,(F.symm_apply_apply _).symm⟩
    simp only [tabulate,Matrix.of_apply,supportTensor,Matrix.one_apply]
    by_cases hij : i = j
    · rw [if_pos (hmem.mpr hij),if_pos hij]
    · rw [if_neg (mt hmem.mp hij),if_neg hij]
  · intro x y h
    apply if_neg
    rintro ⟨i,hi⟩
    have hh : F (e i) = (x,y) := (F.apply_eq_iff_eq_symm_apply).mpr hi
    exact h.elim (fun hn => hn ⟨((),i),congrArg Prod.fst hh⟩)
      (fun hn => hn ⟨((),i),congrArg Prod.snd hh⟩)

theorem support_energy (e : I ↪ Entries A) :
    ∑ x, supportTensor e x ^ 2 = (Fintype.card I:ℝ) := by
  have h : (∑ x, supportTensor e x ^ 2) = ∑ _ : I, (1:ℝ) := by
    symm
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro x hx
      simp [supportTensor,hx]
    · intro i
      simp [supportTensor]
  simp [h]

end TongWorld.ArithmeticCuts
end
