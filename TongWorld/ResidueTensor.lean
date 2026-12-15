import TongWorld.ResidueCP
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Combining real CP lifts of integral tensors -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} {M R S : ℕ} {A B : I → I → I → ℤ}

/-- Concatenating the two families lifts their pointwise sum. -/
theorem residue_cp_add (ha : ResidueCP M R A) (hb : ResidueCP M S B) :
    ResidueCP M (R+S) (fun x y z => A x y z + B x y z) := by
  obtain ⟨a,b,c,U,hu,hU⟩ := ha
  obtain ⟨d,e,f,V,hv,hV⟩ := hb
  let join (u : Fin R → I → ℝ) (v : Fin S → I → ℝ) := Sum.elim u v ∘ finSumFinEquiv.symm
  refine ⟨join a d,join b e,join c f,fun x y z => U x y z + V x y z,?_,
    fun x y z => (hU x y z).add (hV x y z)⟩
  intro x y z
  rw [← finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  simp only [join,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
    hu,hv,Int.cast_add]

/-- Indexing pairs of summands lifts the pointwise product. -/
theorem residue_cp_mul (ha : ResidueCP M R A) (hb : ResidueCP M S B) :
    ResidueCP M (R*S) (fun x y z => A x y z * B x y z) := by
  obtain ⟨a,b,c,U,hu,hU⟩ := ha
  obtain ⟨d,e,f,V,hv,hV⟩ := hb
  let pair (u : Fin R → I → ℝ) (v : Fin S → I → ℝ) (l : Fin (R*S)) (x : I) :=
    u (finProdFinEquiv.symm l).1 x * v (finProdFinEquiv.symm l).2 x
  refine ⟨pair a d,pair b e,pair c f,fun x y z => U x y z * V x y z,?_,
    fun x y z => (hU x y z).mul (hV x y z)⟩
  intro x y z
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type,Int.cast_mul,← hu,← hv,Finset.sum_mul_sum]
  simp only [pair,Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

private theorem residue_budget {a b c d : ℕ} (h : b ≤ a) (h' : d ≤ c) :
    a*c - b*d = (a-b)*c + b*(c-d) := by
  rw [Nat.sub_mul,Nat.mul_sub]
  have h₁ := Nat.mul_le_mul_right c h
  have h₂ := Nat.mul_le_mul_left b h'
  omega

/-- Expand the difference of products at one coordinate at a time.
The contribution of each term uses the corresponding difference of ranks. -/
theorem residue_tensor {J : Type*} [Fintype J] [DecidableEq J]
    (a b : J → ℕ) (h : ∀ j, b j ≤ a j) (A B : J → I → I → I → ℤ)
    (hu : ∀ j, ResidueCP M (a j) (A j))
    (hv : ∀ j, ResidueCP M (b j) (B j))
    (hw : ∀ j, ResidueCP M (a j - b j) (fun x y z => A j x y z - B j x y z)) :
    ResidueCP M ((∏ j, a j) - (∏ j, b j))
      (fun x y z => (∏ j, A j x y z) - (∏ j, B j x y z)) := by
  have aux (s : Finset J) : (∏ j ∈ s, b j) ≤ ∏ j ∈ s, a j ∧
      ResidueCP M (∏ j ∈ s, a j) (fun x y z => ∏ j ∈ s, A j x y z) ∧
      ResidueCP M ((∏ j ∈ s, a j) - (∏ j ∈ s, b j))
        (fun x y z => (∏ j ∈ s, A j x y z) - (∏ j ∈ s, B j x y z)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,sub_self]
      exact ⟨le_rfl,⟨fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ _ _ => 1,
          fun _ _ _ => by simp,fun _ _ _ => Int.ModEq.refl _⟩,
        ⟨0,0,0,0,fun _ _ _ => by simp,fun _ _ _ => Int.ModEq.refl _⟩⟩
    | @insert i s hi ih =>
      obtain ⟨hle,hprod,hdiff⟩ := ih
      simp only [Finset.prod_insert hi]
      refine ⟨Nat.mul_le_mul (h i) hle,residue_cp_mul (hu i) hprod,?_⟩
      rw [residue_budget (h i) hle]
      convert residue_cp_add (residue_cp_mul (hw i) hprod) (residue_cp_mul (hv i) hdiff) using 1
      funext x y z
      rw [sub_mul,mul_sub,sub_add_sub_cancel]
  exact (aux Finset.univ).2.2

end TongWorld.ArithmeticCuts
