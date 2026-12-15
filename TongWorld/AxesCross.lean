import TongWorld.AxesMissing

/-! # A leading valuation in one kernel forces high missing pivots elsewhere -/

namespace TongWorld.ArithmeticCuts
open Matrix Finset

variable {n t s : ℕ} {K : Type*} [Field K]
variable {A B : Fin n → Fin n → Fin n → K}

theorem AxesPivot.swap (ha : AxesPivot A t) : AxesPivot (fun i j k => A i k j) t := by
  obtain ⟨x,hx,he⟩ := ha
  exact ⟨x,hx,fun j k => he k j⟩

/-- Two kernel vectors in different summands and different modes have
leading valuations of sum at least n. -/
theorem axes_cross
    (he : ∀ i j k, A i j k + B j i k = if i.val+j.val+k.val=n-1 then 1 else 0)
    (ha : AxesPivot A t) (hb : AxesPivot B s) : n ≤ t+s := by
  obtain ⟨x,⟨⟨a,rfl,hx⟩,hx'⟩,hA⟩ := ha
  obtain ⟨y,⟨⟨b,rfl,hy⟩,hy'⟩,hB⟩ := hb
  by_contra! h
  let k : Fin n := ⟨n-1-a.val-b.val,by omega⟩
  have hk : a.val + b.val + k.val = n-1 := by unfold k; simp; omega
  have hzero : (∑ i, ∑ j, (x i * y j) * (if i.val+j.val+k.val=n-1 then 1 else 0)) = 0 := by
    simp only [← he, mul_add, sum_add_distrib]
    apply add_eq_zero_iff_neg_eq.mpr
    have hzeroA : (∑ i, ∑ j, x i * y j * A i j k) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      simp_rw [mul_comm (x _) (y j),mul_assoc,← mul_sum,hA,mul_zero]
    rw [hzeroA,neg_zero]
    symm
    refine sum_eq_zero fun i _ => ?_
    simp_rw [mul_assoc,← mul_sum,hB,mul_zero]
  rw [sum_eq_single_of_mem a (mem_univ _)] at hzero
  · rw [sum_eq_single_of_mem b (mem_univ _)] at hzero
    · rw [if_pos hk,mul_one] at hzero
      exact mul_ne_zero hx hy hzero
    · intro j _ hj
      split
      · exfalso
        exact hj (Fin.ext (by omega))
      · rw [mul_zero]
  · intro i _ hi
    refine sum_eq_zero fun j _ => ?_
    split
    · by_cases hl : i.val < a.val
      · rw [hx' i hl,zero_mul,zero_mul]
      · rw [hy' j (by omega),mul_zero,zero_mul]
    · rw [mul_zero]

/-- A kernel vector for B cannot annihilate A. The last nonzero row
in a witnessing column gives a missing leading valuation for A. -/
theorem axes_lost
    (he : ∀ i j k, A i j k + B i j k = if i.val+j.val+k.val=n-1 then 1 else 0)
    (hb : AxesPivot B s) : ∃ r : ℕ, s ≤ r ∧ r < n ∧ ¬ AxesPivot A r := by
  classical
  obtain ⟨y,⟨⟨b,rfl,hy⟩,hy'⟩,hB⟩ := hb
  let j : Fin n := ⟨0,Nat.zero_lt_of_lt b.isLt⟩
  let k : Fin n := ⟨n-1-b.val,by omega⟩
  have hk : b.val+j.val+k.val = n-1 := by unfold j k; simp; omega
  have hsum : (∑ i, y i * A i j k) = y b := by
    calc
      _ = ∑ i, y i * (A i j k + B i j k) := by simp only [mul_add,sum_add_distrib,hB,add_zero]
      _ = y b := by
        simp_rw [he]
        rw [sum_eq_single_of_mem b (mem_univ _),if_pos hk,mul_one]
        intro i _ hi
        rw [if_neg (by omega),mul_zero]
  let S := univ.filter fun i => b.val ≤ i.val ∧ A i j k ≠ 0
  have hn : S.Nonempty := by
    apply Classical.byContradiction
    intro hn
    apply hy
    rw [← hsum]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < b.val
    · rw [hy' i hi,zero_mul]
    · have hzero : A i j k = 0 := by
        apply Classical.byContradiction
        intro hne
        exact hn ⟨i,mem_filter.mpr ⟨mem_univ _,le_of_not_gt hi,hne⟩⟩
      rw [hzero,mul_zero]
  obtain ⟨r,hr,hmax⟩ := exists_max_image S Fin.val hn
  obtain ⟨hbr,hr'⟩ := (mem_filter.mp hr).2
  refine ⟨r.val,hbr,r.isLt,?_⟩
  rintro ⟨x,⟨⟨a,ha,hx⟩,hx'⟩,hA⟩
  obtain rfl := Fin.ext ha
  have hzero := hA j k
  rw [sum_eq_single_of_mem a (mem_univ _)] at hzero
  · exact mul_ne_zero hx hr' hzero
  · intro i _ hi
    by_cases hl : i.val < a.val
    · rw [hx' i hl,zero_mul]
    · have hzero : A i j k = 0 := by
        apply Classical.byContradiction
        intro hne
        have := hmax i (mem_filter.mpr ⟨mem_univ _,by omega,hne⟩)
        omega
      rw [hzero,mul_zero]

end TongWorld.ArithmeticCuts
