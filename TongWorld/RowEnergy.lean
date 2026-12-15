import TongWorld.CutIntegral

/-! # Counting surviving rows for the two signs

For a fixed sign, keep diagonal rows whose scaled residual is either
zero or that sign. If each sign keeps at most R rows, the two discarded
sets together cost at least 2(N−R). A diagonal entry is charged once
and an off-diagonal entry at most twice.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

private def signRow (E : Matrix I I ℝ) (d : ℕ) (σ : ℤ) (i : I) : Prop :=
  (E i i = 0 ∨ (d:ℝ) * E i i = (σ:ℝ)) ∧ ∀ j, i ≠ j → E i j = 0

private def credit (E : Matrix I I ℝ) (d : ℕ) (σ : ℤ) (i : I) : ℝ :=
  if signRow E d σ i then 1 else 0

private theorem row_charge {d : ℕ} (hd : 0 < d) (E : Matrix I I ℝ)
    (hg : ∀ i j, ∃ k : ℤ, (d:ℝ)*E i j = k) (i : I) :
    2 + ((d:ℝ)*E i i)^2 ≤
      credit E d 1 i + credit E d (-1) i + 2 * ∑ j, ((d:ℝ)*E i j)^2 := by
  let f (j : I) := ((d:ℝ)*E i j)^2
  have hsum : f i + ∑ j ∈ Finset.univ.erase i, f j = ∑ j, f j :=
    Finset.add_sum_erase _ f (Finset.mem_univ _)
  have hdiag : f i ≤ ∑ j, f j :=
    Finset.single_le_sum (f := f) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hn (σ : ℤ) : 0 ≤ credit E d σ i := by unfold credit; split <;> norm_num
  change 2 + f i ≤ credit E d 1 i + credit E d (-1) i + 2 * ∑ j, f j
  by_cases h : ∀ j, i ≠ j → E i j = 0
  · obtain ⟨k,hk⟩ := hg i i
    have hf : f i = (k:ℝ)^2 := by simp only [f,hk]
    by_cases h0 : k = 0
    · have hi : E i i = 0 := (mul_eq_zero.mp (hk.trans (by simp [h0]))).resolve_left
        (by positivity)
      have hc (σ : ℤ) : credit E d σ i = 1 := if_pos ⟨Or.inl hi,h⟩
      rw [hc,hc]
      have hnon : 0 ≤ f i := sq_nonneg _
      linarith only [hdiag,hnon]
    by_cases h1 : k = 1
    · have hc : credit E d 1 i = 1 := if_pos ⟨Or.inr (by rw [hk,h1]),h⟩
      rw [hc]
      norm_num [h1] at hf
      linarith only [hf,hdiag,hn (-1)]
    by_cases hm : k = -1
    · have hc : credit E d (-1) i = 1 := if_pos ⟨Or.inr (by rw [hk,hm]),h⟩
      rw [hc]
      norm_num [hm] at hf
      linarith only [hf,hdiag,hn 1]
    have hlarge : 2 ≤ (k:ℝ)^2 := by
      have hh : 2 ≤ k^2 := by
        rcases (show k ≤ -2 ∨ 2 ≤ k by omega) with h'|h' <;> nlinarith
      exact_mod_cast hh
    linarith only [hf,hlarge,hdiag,hn 1,hn (-1)]
  · push_neg at h
    obtain ⟨j,hij,hj⟩ := h
    obtain ⟨k,hk⟩ := hg i j
    have h0 : k ≠ 0 := by
      intro hz
      exact mul_ne_zero (by positivity) hj (hk.trans (by simp [hz]))
    have h1 : 1 ≤ f j := by
      unfold f
      rw [hk,one_le_sq_iff_one_le_abs]
      exact_mod_cast Int.one_le_abs h0
    have hrest := Finset.single_le_sum (f := f) (fun _ _ => sq_nonneg _)
      (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩)
    have hnon : 0 ≤ f i := sq_nonneg _
    linarith only [hnon,hsum,hrest,h1,hn 1,hn (-1)]

theorem sign_row_energy {s R d : ℕ} (hn : Fintype.card I = s + R)
    (hd : 0 < d) (E : Matrix I I ℝ) (hg : ∀ i j, ∃ k : ℤ, (d:ℝ)*E i j = k)
    (cap : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∀ T : Finset I,
      (∀ i ∈ T, (E i i = 0 ∨ (d:ℝ) * E i i = (σ:ℝ)) ∧ ∀ j, i ≠ j → E i j = 0) →
        T.card ≤ R) :
    2 * (s:ℝ) + (d:ℝ)^2 * (∑ i, E i i ^ 2) ≤
      2 * ((d:ℝ)^2 * (∑ i, ∑ j, E i j ^ 2)) := by
  have bound (σ : ℤ) (hs : σ = 1 ∨ σ = -1) : ∑ i, credit E d σ i ≤ (R:ℝ) := by
    unfold credit
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (cap σ hs (Finset.univ.filter (signRow E d σ))
      fun _ hi => (Finset.mem_filter.mp hi).2)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row_charge hd E hg i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hn,
    nsmul_eq_mul, Nat.cast_add, mul_pow, ← Finset.mul_sum] at h
  linarith only [h,bound 1 (Or.inl rfl),bound (-1) (Or.inr rfl)]

end TongWorld.ArithmeticCuts
end
