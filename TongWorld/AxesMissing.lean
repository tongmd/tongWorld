import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Leading valuations missing from the kernel of a flattening -/

namespace TongWorld.ArithmeticCuts
open Matrix Finset
variable {n R : ℕ} {K : Type*} [Field K]

/-- The least occupied coordinate of a vector. -/
def AxesLead (x : Fin n → K) (i : ℕ) : Prop :=
  (∃ j : Fin n, j.val = i ∧ x j ≠ 0) ∧ (∀ j, j.val < i → x j = 0)

/-- An attainable leading valuation in the first input kernel. -/
def AxesPivot (A : Fin n → Fin n → Fin n → K) (i : ℕ) : Prop :=
  ∃ x, AxesLead x i ∧ ∀ j k, ∑ u, x u * A u j k = 0

private theorem axes_ker {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J K) (h : M.rank < Fintype.card I) :
    ∃ x : I → K, x ≠ 0 ∧ x ᵥ* M = 0 := by
  have hn : ¬ Function.Injective (fun v => v ᵥ* M) := by
    intro hi
    exact h.ne (Matrix.vecMul_injective_iff.mp hi).rank_matrix
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨u,v,he,hne⟩ := hn
  exact ⟨u-v,sub_ne_zero.mpr hne,by rw [sub_vecMul,he,sub_self]⟩

private theorem axes_lead (x : Fin n → K) (h : x ≠ 0) :
    ∃ i : Fin n, AxesLead x i.val := by
  classical
  have hn : (univ.filter fun i => x i ≠ 0).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨r,hr,hmin⟩ := exists_min_image _ Fin.val hn
  refine ⟨r,⟨r,rfl,(mem_filter.mp hr).2⟩,?_⟩
  intro j hj
  by_contra hne
  exact not_le_of_gt hj (hmin j (mem_filter.mpr ⟨mem_univ _,hne⟩))

theorem axes_defect (A : Fin n → Fin n → Fin n → K)
    (ha : (Matrix.of fun i (jk : Fin n × Fin n) => A i jk.1 jk.2).rank < n) :
    ∃ i : ℕ, AxesPivot A i := by
  obtain ⟨x,hx,hker⟩ := axes_ker (Matrix.of fun i (jk : Fin n × Fin n) => A i jk.1 jk.2)
    (by rwa [Fintype.card_fin])
  obtain ⟨i,hi⟩ := axes_lead x hx
  exact ⟨i.val,x,hi,fun j k => congrFun hker (j,k)⟩

/-- Rows at missing leading valuations are linearly independent. -/
theorem axes_missing (A : Fin n → Fin n → Fin n → K)
    (ha : (Matrix.of fun i (jk : Fin n × Fin n) => A i jk.1 jk.2).rank ≤ R) :
    ∃ X : Finset ℕ, X.card ≤ R ∧ ∀ i < n, i ∈ X ↔ ¬ AxesPivot A i := by
  classical
  let S := univ.filter fun i : Fin n => ¬ AxesPivot A i.val
  refine ⟨S.image Fin.val, ?_, ?_⟩
  · rw [card_image_of_injective S Fin.val_injective]
    let M := Matrix.of fun i (jk : Fin n × Fin n) => A i jk.1 jk.2
    let P := M.submatrix (fun i : S => i.val) id
    have hr : P.rank ≤ M.rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      apply Submodule.finrank_mono
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.val,rfl⟩
    by_contra! h
    obtain ⟨x,hx,hker⟩ := axes_ker P (by rw [Fintype.card_coe]; exact (hr.trans ha).trans_lt h)
    let y := fun i : Fin n => if hi : i ∈ S then x ⟨i,hi⟩ else 0
    have hy : y ≠ 0 := by
      intro hzero
      apply hx
      funext i
      simpa [y,i.property] using congrFun hzero i.val
    obtain ⟨i,hi⟩ := axes_lead y hy
    have hi' : i ∈ S := by
      obtain ⟨j,hj,hne⟩ := hi.1
      obtain rfl := Fin.ext hj
      by_contra hn
      exact hne (dif_neg hn)
    refine (mem_filter.mp hi').2 ⟨y,hi,?_⟩
    intro j k
    rw [← sum_subset (subset_univ S) (fun i _ h => by rw [show y i = 0 from dif_neg h,zero_mul])]
    rw [sum_subtype (p := fun i => i ∈ S) (F := inferInstanceAs (Fintype S)) S (fun i => Iff.rfl)]
    have he : ∑ i : S, x i * A i.val j k = 0 := congrFun hker (j,k)
    simpa [y] using he
  · intro i hi
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    · intro h
      exact mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

end TongWorld.ArithmeticCuts
