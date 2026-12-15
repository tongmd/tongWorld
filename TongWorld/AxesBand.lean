import Mathlib.Data.Matrix.Rank

/-! # Antitriangular matrices and the last nonzero entry -/

namespace TongWorld.ArithmeticCuts

open Matrix Finset
variable {l t r s : ℕ} {K : Type*} [Field K]

/-- The indicated antidiagonal is nonzero and everything beyond it vanishes. -/
def AxesBand (M : Matrix (Fin l) (Fin t) K) (r : ℕ) : Prop :=
  ∀ i j, (i.val+j.val+1=r → M i j ≠ 0) ∧ (r ≤ i.val+j.val → M i j = 0)

private theorem axes_first {m : ℕ} (x : Fin m → K) (h : x ≠ 0) :
    ∃ i : Fin m, x i ≠ 0 ∧ ∀ j, j.val < i.val → x j = 0 := by
  classical
  have hn : (univ.filter fun i => x i ≠ 0).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ Fin.val hn
  refine ⟨i,(mem_filter.mp hi).2,?_⟩
  intro j hj
  by_contra hne
  exact not_le_of_gt hj (hmin j (mem_filter.mpr ⟨mem_univ _,hne⟩))

private theorem axes_last {M : Matrix (Fin l) (Fin t) K} (hM : AxesBand M r)
    {x : Fin t → K} {a : Fin t} (ha : x a ≠ 0) (ha' : ∀ j, j.val < a.val → x j = 0)
    {i : Fin l} (hi : i.val+a.val+1=r) :
    (M *ᵥ x) i ≠ 0 ∧ ∀ j : Fin l, i.val < j.val → (M *ᵥ x) j = 0 := by
  constructor
  · change ∑ j, M i j * x j ≠ 0
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · exact mul_ne_zero ((hM i a).1 hi) ha
    · intro j _ hj
      by_cases h : j.val < a.val
      · rw [ha' j h,mul_zero]
      · rw [(hM i j).2 (by omega),zero_mul]
  · intro j hj
    change ∑ k, M j k * x k = 0
    refine sum_eq_zero fun k _ => ?_
    by_cases h : k.val < a.val
    · rw [ha' k h,mul_zero]
    · rw [(hM j k).2 (by omega),zero_mul]

/-- A pair of triangular tests rules out both unknowns, without
inverting the middle matrix. This is used twice with r and s exchanged. -/
theorem axes_band_zero (hr : t ≤ r) (hs : t ≤ s) (he : r+s=l+t)
    {P : Matrix (Fin l) (Fin l) K} {Q : Matrix (Fin l) (Fin t) K}
    {W : Matrix (Fin t) (Fin l) K}
    (hP : AxesBand P l) (hQ : AxesBand Q r) (hW : AxesBand W s)
    {x : Fin l → K} {a : Fin t → K} (h : P *ᵥ x = Q *ᵥ a) (hz : W *ᵥ x = 0) :
    x = 0 ∧ a = 0 := by
  have hx : x = 0 := by
    by_contra hx
    obtain ⟨b,hb,hb'⟩ := axes_first x hx
    let i : Fin l := ⟨l-1-b.val, by omega⟩
    have hi : i.val+b.val+1=l := by unfold i; simp; omega
    obtain ⟨hP₁,hP₂⟩ := axes_last hP hb hb' hi
    have ha : a ≠ 0 := by
      intro ha
      rw [h,ha,Matrix.mulVec_zero] at hP₁
      exact hP₁ rfl
    obtain ⟨c,hc,hc'⟩ := axes_first a ha
    let j : Fin l := ⟨r-1-c.val, by omega⟩
    have hj : j.val+c.val+1=r := by unfold j; simp; omega
    obtain ⟨hQ₁,hQ₂⟩ := axes_last hQ hc hc' hj
    have hij : i.val = j.val := by
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact False.elim (hQ₁ ((congrFun h.symm j).trans (hP₂ j hlt)))
      · exact heq
      · exact False.elim (hP₁ ((congrFun h i).trans (hQ₂ i hgt)))
    let u : Fin t := ⟨t-1-c.val,by omega⟩
    have hu : u.val+b.val+1=s := by unfold u; simp; omega
    exact (axes_last hW hb hb' hu).1 (congrFun hz u)
  refine ⟨hx,?_⟩
  by_contra ha
  obtain ⟨c,hc,hc'⟩ := axes_first a ha
  let j : Fin l := ⟨r-1-c.val, by omega⟩
  have hj : j.val+c.val+1=r := by unfold j; simp; omega
  rw [hx,Matrix.mulVec_zero] at h
  exact (axes_last hQ hc hc' hj).1 (congrFun h.symm j)

end TongWorld.ArithmeticCuts
