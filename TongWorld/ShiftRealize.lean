import TongWorld.ShiftLimitBase

/-! # Simultaneously realizing three coordinate kernels

Match the complementary coordinates in the three modes. Placing one
unit entry at each matched triple gives an integral tensor of CP rank
at most R. Its three flattenings have rank R over every field.
-/

namespace TongWorld.ArithmeticCuts.Pencil.ShiftLimit
open Module TriCut Matrix Finset

variable {n R : ℕ} {K : Type*} [Field K] {P Q S : ℕ → Prop}

private theorem complement (hr : R ≤ n) (hx : finrank K (coords n K P) = n-R) :
    ∃ u : Fin R → Fin n, Function.Injective u ∧
      (∀ r, ¬ P (u r).val) ∧ ∀ i : Fin n, ¬ P i.val → ∃ r, u r = i := by
  classical
  let I (i : Fin n) := P i.val
  let e := (Fintype.equivFin {i // I i}).symm
  have hcard : finrank K (coords n K P) = Fintype.card {i // I i} := by
    apply coord_rank P K (fun j => (e j).val)
    · exact Subtype.val_injective.comp e.injective
    · exact fun j => (e j).property
    · intro i hi
      exact ⟨e.symm ⟨i,hi⟩,by simp⟩
  have hsize : Fintype.card {i // ¬ I i} = R := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,← hcard,hx]
    omega
  let a := (Fintype.equivFinOfCardEq hsize).symm
  refine ⟨fun j => (a j).val,Subtype.val_injective.comp a.injective,
    fun j => (a j).property,fun i hi => ?_⟩
  exact ⟨a.symm ⟨i,hi⟩,by simp⟩

private def matched (F : Type*) [Semiring F] (u v w : Fin R → Fin n) : Table n F :=
  fun i j k => ∑ r, if u r = i ∧ v r = j ∧ w r = k then 1 else 0

variable {u v w : Fin R → Fin n}

private theorem matched_turn :
    turn (matched K u v w) = matched K v w u := by
  funext i j k
  simp only [turn,matched,and_assoc,and_left_comm,and_comm]

private theorem matched_sum (x : V n K) (j k : Fin n) :
    (x ᵥ* flat (matched K u v w)) (j,k) =
      ∑ r, if v r = j ∧ w r = k then x (u r) else 0 := by
  change (∑ i, x i * ∑ r, if u r = i ∧ v r = j ∧ w r = k then 1 else 0) = _
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_eq_single_of_mem (u r) (mem_univ _)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

private theorem matched_null (hv : Function.Injective v)
    (hu : ∀ r, ¬ P (u r).val) (hall : ∀ i : Fin n, ¬ P i.val → ∃ r, u r = i) :
    null (matched K u v w) = coords n K P := by
  ext x
  change x ᵥ* flat (matched K u v w) = 0 ↔ ∀ i : Fin n, ¬ P i.val → x i = 0
  constructor
  · intro h i hi
    obtain ⟨r,rfl⟩ := hall i hi
    have hp := congrFun h (v r,w r)
    rw [matched_sum,sum_eq_single_of_mem r (mem_univ _)] at hp
    · simpa using hp
    · intro p _ hp
      simp [show v p ≠ v r from fun he => hp (hv he)]
  · intro h
    funext jk
    obtain ⟨j,k⟩ := jk
    rw [matched_sum]
    exact sum_eq_zero fun r _ => by simp [h _ (hu r)]

private theorem matched_cp : CP R (matched ℤ u v w) := by
  refine ⟨fun r i => if u r = i then 1 else 0,fun r j => if v r = j then 1 else 0,
    fun r k => if w r = k then 1 else 0,fun i j k => ?_⟩
  rw [matched,Int.cast_sum]
  refine sum_congr rfl fun r _ => ?_
  by_cases hu : u r = i <;> by_cases hv : v r = j <;> by_cases hw : w r = k <;>
    simp [hu,hv,hw]

private theorem rank_of_null {A : Table n K} (hr : R ≤ n)
    (hx : finrank K (coords n K P) = n-R) (he : null A = coords n K P) :
    (flat A).rank = R := by
  have h := null_size A
  rw [he,hx] at h
  omega

/-- The three prescribed kernels are realized by a single integral tensor
after extension to the given field. -/
theorem realize_coords_cp (hr : R ≤ n) (hx : finrank K (coords n K P) = n-R)
    (hy : finrank K (coords n K Q) = n-R) (hz : finrank K (coords n K S) = n-R) :
    ∃ A : Table n K, null A = coords n K P ∧ null (turn A) = coords n K Q ∧
      null (turn (turn A)) = coords n K S ∧ (flat A).rank = R ∧
      (flat (turn A)).rank = R ∧ (flat (turn (turn A))).rank = R ∧
      ∃ T : Table n ℤ, CP R T ∧ A = fun i j k => (T i j k : K) := by
  obtain ⟨u,hu,pu,eu⟩ := complement hr hx
  obtain ⟨v,hv,pv,ev⟩ := complement hr hy
  obtain ⟨w,hw,pw,ew⟩ := complement hr hz
  have h₁ : null (matched K u v w) = coords n K P := matched_null hv pu eu
  have h₂ : null (matched K v w u) = coords n K Q := matched_null hw pv ev
  have h₃ : null (matched K w u v) = coords n K S := matched_null hu pw ew
  refine ⟨matched K u v w,?_⟩
  rw [matched_turn,matched_turn]
  refine ⟨h₁,h₂,h₃,rank_of_null hr hx h₁,rank_of_null hr hy h₂,rank_of_null hr hz h₃,
    matched ℤ u v w,matched_cp,?_⟩
  funext i j k
  simp [matched,apply_ite Int.cast]

theorem realize_coords (hr : R ≤ n) (hx : finrank K (coords n K P) = n-R)
    (hy : finrank K (coords n K Q) = n-R) (hz : finrank K (coords n K S) = n-R) :
    ∃ A : Table n K, null A = coords n K P ∧ null (turn A) = coords n K Q ∧
      null (turn (turn A)) = coords n K S ∧ (flat A).rank = R ∧
      (flat (turn A)).rank = R ∧ (flat (turn (turn A))).rank = R := by
  obtain ⟨A,h₁,h₂,h₃,r₁,r₂,r₃,_⟩ := realize_coords_cp hr hx hy hz
  exact ⟨A,h₁,h₂,h₃,r₁,r₂,r₃⟩

end TongWorld.ArithmeticCuts.Pencil.ShiftLimit
