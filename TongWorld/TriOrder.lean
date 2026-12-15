import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.VecNotation

/-! # Pivot positions accessible in a pair of disjoint kernels -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix Module

variable {n : ℕ} {K : Type*} [Field K]

def Leads (x : Fin n → K) (i : Fin n) : Prop :=
  x i ≠ 0 ∧ ∀ j, j < i → x j = 0

def Pivot (P : Submodule K (Fin n → K)) (i : Fin n) : Prop :=
  ∃ x ∈ P, Leads x i

def Above (X : Fin n → Prop) (t : ℕ) : Prop := ∀ i, X i → t ≤ i.val

private theorem leading {x : Fin n → K} (hx : x ≠ 0) : ∃ i, Leads x i := by
  classical
  have h : (Finset.univ.filter fun i => x i ≠ 0).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hl⟩ := Finset.exists_min_image _ id h
  refine ⟨i,(Finset.mem_filter.mp hi).2,fun j hj => ?_⟩
  by_contra hn
  exact not_le_of_gt hj (hl j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))

private theorem many {P : Submodule K (Fin n → K)} {m : ℕ}
    (h : m < finrank K P) (a : Fin m → Fin n) :
    ∃ x ∈ P, x ≠ 0 ∧ ∀ j, x (a j) = 0 := by
  let L : P →ₗ[K] (Fin m → K) := {
    toFun := fun x j => x.val (a j)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hn : ¬ Function.Injective L := by
    intro hi
    have hc := LinearMap.finrank_le_finrank_of_injective hi
    rw [finrank_pi,Fintype.card_fin] at hc
    omega
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨x,y,he,hne⟩ := hn
  refine ⟨x.val-y.val,P.sub_mem x.property y.property,sub_ne_zero.mpr ?_,fun j => ?_⟩
  · exact fun h => hne (Subtype.ext h)
  · exact sub_eq_zero.mpr (congrFun he j)

/-- With m forbidden coordinates, a subspace of dimension above m
still contains a vector whose pivot is outside that list. -/
theorem pivot_many {P : Submodule K (Fin n → K)} {m : ℕ}
    (h : m < finrank K P) (a : Fin m → Fin n) :
    ∃ i, Pivot P i ∧ ∀ j, i ≠ a j := by
  obtain ⟨x,hx,hn,ha⟩ := many h a
  obtain ⟨i,hi⟩ := leading hn
  exact ⟨i,⟨x,hx,hi⟩,fun j he => hi.1 (he ▸ ha j)⟩

/-- Below the first possible pivot of the second space, the pivot of
a sum must come entirely from its first component. -/
theorem pivot_pair {P Q : Submodule K (Fin n → K)} {m : ℕ}
    (h : m < finrank K (P ⊔ Q : Submodule K (Fin n → K))) (t : ℕ)
    (ht : Above (Pivot Q) t) (a : Fin m → Fin n) (ha : ∀ i, t ≤ i.val → ∃ j, i = a j) :
    ∃ i, Pivot P i ∧ ∀ j, i ≠ a j := by
  obtain ⟨i,⟨x,hx,hi⟩,hne⟩ := pivot_many h a
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  have hlt : i.val < t := by
    by_contra! hge
    obtain ⟨j,hj⟩ := ha i hge
    exact hne j hj
  have hzero (j : Fin n) (hj : j ≤ i) : z j = 0 := by
    by_cases hz' : z = 0
    · rw [hz']; rfl
    obtain ⟨r,hr⟩ := leading hz'
    have hr' := ht r ⟨z,hz,hr⟩
    exact hr.2 _ (by omega)
  refine ⟨i,⟨y,hy,?_,fun j hj => ?_⟩,hne⟩
  · simpa [hzero i le_rfl] using hi.1
  · simpa [hzero j hj.le] using hi.2 j hj

variable {J : Type*} [Fintype J]

theorem kernel_size (A : Matrix (Fin n) J K) :
    A.rank + finrank K (LinearMap.ker A.vecMulLinear) = n := by
  have h := A.vecMulLinear.finrank_range_add_finrank_ker
  rwa [range_vecMulLinear,← A.rank_eq_finrank_span_row,finrank_pi,Fintype.card_fin] at h

def OpenFour (X Y : Fin 8 → Prop) : Prop :=
  ∀ (t : ℕ), Above Y t → ∀ a : Fin 4 → Fin 8, (∀ i, t ≤ i.val → ∃ j, i = a j) →
    ∃ i, X i ∧ ∀ j, i ≠ a j

structure Profile (X Y : Fin 8 → Prop) : Prop where
  three : ∀ a : Fin 2 → Fin 8, ∃ i, X i ∧ ∀ j, i ≠ a j
  two : ∀ a : Fin 1 → Fin 8, ∃ i, Y i ∧ ∀ j, i ≠ a j
  left : OpenFour X Y
  right : OpenFour Y X

theorem kernel_profile (A B : Matrix (Fin 8) J K)
    (ha : A.rank ≤ 5) (hb : B.rank ≤ 6)
    (hd : ∀ x, x ᵥ* A = 0 → x ᵥ* B = 0 → x = 0) :
    Profile (Pivot (LinearMap.ker A.vecMulLinear)) (Pivot (LinearMap.ker B.vecMulLinear)) := by
  have hi : LinearMap.ker A.vecMulLinear ⊓ LinearMap.ker B.vecMulLinear = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx => hd x hx.1 hx.2
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker A.vecMulLinear) (LinearMap.ker B.vecMulLinear)
  rw [hi,finrank_bot,add_zero] at h
  have h₁ := kernel_size A
  have h₂ := kernel_size B
  refine ⟨pivot_many (by omega),pivot_many (by omega),pivot_pair (by omega),pivot_pair ?_⟩
  rw [sup_comm]
  omega

end TongWorld.ArithmeticCuts.TriCut
