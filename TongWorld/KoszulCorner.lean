import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Fin

/-! # Rigidity of a summand with two input ranks at most two -/

namespace TongWorld.ArithmeticCuts

open Matrix

variable {K : Type*} [Field K]

private theorem corner_kernel {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J K) (h : M.rank < Fintype.card I) :
    ∃ x : I → K, x ≠ 0 ∧ x ᵥ* M = 0 := by
  have hn : ¬ Function.Injective (fun v => v ᵥ* M) := by
    intro hi
    exact h.ne (Matrix.vecMul_injective_iff.mp hi).rank_matrix
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨u,v,he,hne⟩ := hn
  exact ⟨u-v,sub_ne_zero.mpr hne,by rw [sub_vecMul,he,sub_self]⟩

/-- Any three rows satisfy a nontrivial relation. -/
private theorem corner_depend {I : Type*} [Fintype I] (A : I → I → I → K)
    (ha : (Matrix.of fun i (jk : I × I) => A i jk.1 jk.2).rank ≤ 2) (s t u : I) :
    ∃ α β γ : K, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) ∧
      ∀ j k, α*A s j k + β*A t j k + γ*A u j k = 0 := by
  let M := Matrix.of fun i (jk : I × I) => A i jk.1 jk.2
  let e : Fin 3 → I := ![s,t,u]
  have hr : (M.submatrix e id).rank ≤ M.rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  obtain ⟨x,hx,hz⟩ := corner_kernel (M.submatrix e id)
    ((hr.trans ha).trans_lt (by simp))
  refine ⟨x 0,x 1,x 2,?_,?_⟩
  · by_contra! h
    apply hx
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro j k
    have h : ∑ i : Fin 3, x i * A (e i) j k = 0 := congrFun hz (j,k)
    rw [Fin.sum_univ_three] at h
    exact h

variable {l : ℕ}

private abbrev CornerIdx (l : ℕ) := Fin (l+2)
private abbrev CornerTensor (l : ℕ) (K : Type*) := CornerIdx l → CornerIdx l → CornerIdx l → K

/-- A kernel vector for the other summand contracts A to a Hankel matrix.
Its outermost nonzero antidiagonal is determined by the first nonzero
coefficient of the vector. -/
private theorem corner_contract (A B : CornerTensor l K)
    (he : ∀ i j k, A i j k+B i j k = if i.val+j.val+k.val=l+1 then 1 else 0)
    (hb : (Matrix.of fun i (jk : CornerIdx l × CornerIdx l) => B i jk.1 jk.2).rank < l+2) :
    ∃ (x : CornerIdx l → K) (r : CornerIdx l), x r ≠ 0 ∧
      (∀ i, i.val < r.val → x i = 0) ∧
      (∀ j k, r.val+j.val+k.val = l+1 → (∑ i, x i * A i j k) = x r) ∧
      (∀ j k, l+1 < r.val+j.val+k.val → (∑ i, x i * A i j k) = 0) := by
  classical
  obtain ⟨x,hx,hb0⟩ := corner_kernel
    (Matrix.of fun i (jk : CornerIdx l × CornerIdx l) => B i jk.1 jk.2)
    (by rwa [Fintype.card_fin])
  have hn : (Finset.univ.filter fun i => x i ≠ 0).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image _ Fin.val hn
  have hz (i : CornerIdx l) (hi : i.val < r.val) : x i = 0 := by
    by_contra h
    exact not_le_of_gt hi (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have ht (j k : CornerIdx l) : (∑ i, x i * A i j k) =
      ∑ i, x i * (if i.val+j.val+k.val=l+1 then 1 else 0) := by
    have hb' : ∑ i, x i * B i j k = 0 := congrFun hb0 (j,k)
    simp only [← he,mul_add, Finset.sum_add_distrib,hb',add_zero]
  refine ⟨x,r,(Finset.mem_filter.mp hr).2,hz,?_,?_⟩
  · intro j k h
    rw [ht,Finset.sum_eq_single_of_mem r (Finset.mem_univ _),if_pos h,mul_one]
    intro i _ hi
    rw [if_neg (by omega),mul_zero]
  · intro j k h
    rw [ht]
    apply Finset.sum_eq_zero
    intro i _
    split
    · rw [hz i (by omega),zero_mul]
    · rw [mul_zero]

private theorem corner_collapse (A : CornerTensor l K)
    (ha : (Matrix.of fun j (ik : CornerIdx l × CornerIdx l) => A ik.1 j ik.2).rank ≤ 2)
    (x : CornerIdx l → K) (r : CornerIdx l) (hr : r.val ≤ l) (hx : x r ≠ 0)
    (hp : ∀ j k, r.val+j.val+k.val = l+1 → (∑ i, x i * A i j k) = x r)
    (hz : ∀ j k, l+1 < r.val+j.val+k.val → (∑ i, x i * A i j k) = 0) :
    ∀ i j k, 2 ≤ j.val → A i j k = 0 := by
  intro i j k hj
  obtain ⟨a,b,c,hne,hdep⟩ := corner_depend (fun j i => A i j) ha 0 1 j
  have hh (s : CornerIdx l) : a*(∑ u, x u * A u 0 s) +
      b*(∑ u, x u * A u 1 s) + c*(∑ u, x u * A u j s) = 0 := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro u _
    rw [mul_left_comm a, mul_left_comm b, mul_left_comm c, ← mul_add, ← mul_add,
      hdep, mul_zero]
  have ha0 : a = 0 := by
    let s : CornerIdx l := ⟨l+1-r.val,by omega⟩
    have he := hh s
    have hs : r.val+s.val = l+1 := by unfold s; simp; omega
    rw [hp 0 s (by simp; omega),hz 1 s (by simp; omega),hz j s (by omega),mul_zero,
      mul_zero,add_zero,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hx
  have hb0 : b = 0 := by
    let s : CornerIdx l := ⟨l-r.val,by omega⟩
    have he := hh s
    have hs : r.val+s.val = l := by unfold s; simp; omega
    rw [ha0,zero_mul,zero_add,hp 1 s (by simp; omega),hz j s (by omega),mul_zero,
      add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hx
  have hc : c ≠ 0 := by simpa only [ha0,hb0,ne_eq,not_true_eq_false,false_or] using hne
  have he := hdep i k
  rw [ha0,hb0,zero_mul,zero_mul,zero_add,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left hc

/-- The leading kernel position is at least l. In particular A has a
nonzero entry in a row of index at least two. Either the last row is
the expected point mass, or every column of index at least two vanishes. -/
private theorem corner_end (hl : 2 ≤ l) (A B : CornerTensor l K)
    (he : ∀ i j k, A i j k+B i j k = if i.val+j.val+k.val=l+1 then 1 else 0)
    (ha : (Matrix.of fun j (ik : CornerIdx l × CornerIdx l) => A ik.1 j ik.2).rank ≤ 2)
    (hb : (Matrix.of fun i (jk : CornerIdx l × CornerIdx l) => B i jk.1 jk.2).rank < l+2) :
    (∃ i j k, 2 ≤ i.val ∧ A i j k ≠ 0) ∧
    ((∀ j k, A (Fin.last (l+1)) j k = if j=0 ∧ k=0 then 1 else 0) ∨
     (∀ i j k, 2 ≤ j.val → A i j k = 0)) := by
  obtain ⟨x,r,hx,hmin,hp,hz⟩ := corner_contract A B he hb
  have hkill (hr : r.val ≤ l) := corner_collapse A ha x r hr hx hp hz
  have hr : l ≤ r.val := by
    by_contra! h
    let j : CornerIdx l := ⟨2,by omega⟩
    let k : CornerIdx l := ⟨l-1-r.val,by omega⟩
    have heq := hp j k (by unfold j k; simp; omega)
    apply hx
    rw [← heq]
    exact Finset.sum_eq_zero fun i _ => by rw [hkill h.le i j k le_rfl,mul_zero]
  constructor
  · by_contra! h
    let s : CornerIdx l := ⟨l+1-r.val,by omega⟩
    have heq := hp 0 s (by unfold s; simp; omega)
    apply hx
    rw [← heq]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < r.val
    · rw [hmin i hi,zero_mul]
    · rw [h i 0 s (by omega),mul_zero]
  · by_cases h : r.val ≤ l
    · exact Or.inr (hkill h)
    left
    have hr' : r = Fin.last (l+1) := by apply Fin.ext; simp; omega
    subst r
    intro j k
    have heq : (∑ i, x i * A i j k) = x (Fin.last (l+1)) * A (Fin.last (l+1)) j k := by
      refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun i _ hi => ?_
      rw [hmin i (lt_of_le_of_ne (Fin.le_last i) (fun e => hi (Fin.ext e))),zero_mul]
    apply mul_left_cancel₀ hx
    rw [← heq]
    split_ifs with h₀
    · obtain ⟨rfl,rfl⟩ := h₀
      rw [hp 0 0 (by simp),mul_one]
    · simp only [Fin.ext_iff,Fin.val_zero] at h₀
      rw [hz j k (by simp only [Fin.val_last]; omega),mul_zero]

private theorem corner_axis (A : CornerTensor l K)
    (ha : (Matrix.of fun i (jk : CornerIdx l × CornerIdx l) => A i jk.1 jk.2).rank ≤ 2)
    (hrow : ∀ j k, A (Fin.last (l+1)) j k = if j=0 ∧ k=0 then 1 else 0)
    (hcol : ∀ i k, A i (Fin.last (l+1)) k = if i=0 ∧ k=0 then 1 else 0)
    (i j k : CornerIdx l) (hi : i ≠ 0) (hj : j ≠ 0 ∨ k ≠ 0) : A i j k = 0 := by
  obtain ⟨a,b,c,hne,hdep⟩ := corner_depend A ha 0 (Fin.last (l+1)) i
  have hl : Fin.last (l+1) ≠ 0 := by simp [Fin.ext_iff]
  have ha0 : a = 0 := by
    simpa [hcol,hl,hi] using hdep (Fin.last (l+1)) 0
  have hc : c ≠ 0 := by
    intro hc
    have hb0 : b = 0 := by simpa [ha0,hrow,hc] using hdep 0 0
    simp [ha0,hb0,hc] at hne
  have hzero : ¬(j=0 ∧ k=0) := fun h => hj.elim (· h.1) (· h.2)
  have h := hdep j k
  rw [ha0,zero_mul,zero_add,hrow,if_neg hzero,mul_zero,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left hc

/-- A summand of input ranks at most two is confined to the three axes
whenever the complement loses rank at both inputs. -/
theorem koszul_corner {l : ℕ} {K : Type*} [Field K] (hl : 2 ≤ l)
    (A B : Fin (l+2) → Fin (l+2) → Fin (l+2) → K)
    (he : ∀ i j k, A i j k+B i j k = if i.val+j.val+k.val=l+1 then 1 else 0)
    (ha : (Matrix.of fun i (jk : Fin (l+2) × Fin (l+2)) => A i jk.1 jk.2).rank ≤ 2)
    (hb : (Matrix.of fun i (jk : Fin (l+2) × Fin (l+2)) => B i jk.1 jk.2).rank < l+2)
    (ha' : (Matrix.of fun j (ik : Fin (l+2) × Fin (l+2)) => A ik.1 j ik.2).rank ≤ 2)
    (hb' : (Matrix.of fun j (ik : Fin (l+2) × Fin (l+2)) => B ik.1 j ik.2).rank < l+2) :
    ∀ i j k, (i ≠ 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ k ≠ 0) ∨ (j ≠ 0 ∧ k ≠ 0) → A i j k = 0 := by
  obtain ⟨⟨a,b,c,ha₂,habc⟩,h₁⟩ := corner_end hl A B he ha' hb
  obtain ⟨⟨x,y,z,hx₂,hxyz⟩,h₂⟩ := corner_end hl (fun j i => A i j) (fun j i => B i j)
    (fun j i k => by rw [he, Nat.add_comm i.val j.val]) ha hb'
  have hrow := h₁.resolve_right fun h => hxyz (h y x z hx₂)
  have hcol := h₂.resolve_right fun h => habc (h b a c ha₂)
  intro i j k h
  rcases h with ⟨hi,hj⟩ | ⟨hi,hk⟩ | ⟨hj,hk⟩
  · exact corner_axis A ha hrow hcol i j k hi (Or.inl hj)
  · exact corner_axis A ha hrow hcol i j k hi (Or.inr hk)
  · exact corner_axis (fun j i => A i j) ha' hcol hrow j i k hj (Or.inr hk)

end TongWorld.ArithmeticCuts
