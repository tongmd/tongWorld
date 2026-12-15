import TongWorld.MultiMerge

/-! # Lower bounds for a sum of products on an addition table -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    {m R d : ℕ} {ε : ℝ}

/-- On a slice with no more than the average error, the sum factors through
a space of dimension R. Only the sum needs to have denominator d. -/
private theorem multi_minor (hm : 2 ≤ m)
    (hf : MultiFeasible (fun i j : I => i+j) m R d ε) :
    ∃ W : Matrix I I ℝ, (∑ i, ∑ k, (W i k)^2) ≤ ε^2 * Fintype.card I ∧
      ∃ s : ℕ, Fintype.card I ≤ s + R ∧
        ∃ r c : Fin s ↪ I, 1 ≤ (d:ℝ)^R * |(W.submatrix r c).det| := by
  obtain ⟨hd,a,b,c,A,G,E,ha,h,hE⟩ := hf
  obtain ⟨j,hj⟩ : ∃ j, ∑ i, ∑ k, (E i j k)^2 ≤ ε^2 * Fintype.card I := by
    by_contra! hn
    have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hn j
    rw [Finset.sum_comm (f := fun i j => ∑ k, (E i j k)^2)] at hE
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    linarith only [hh,hE]
  let σ := Equiv.addRight j
  have hσ (i k : I) : i+j = σ k ↔ i = k := add_left_inj j
  let U : Matrix I I ℤ := Matrix.of fun i k => A i j (σ k)
  let V : Matrix I I ℤ := Matrix.of fun i k => G i j (σ k)
  let W : Matrix I I ℝ := Matrix.of fun i k => E i j (σ k)
  let L : Matrix I (Fin R) ℝ := Matrix.of fun i l => a l i * b l j
  let T : Matrix (Fin R) I ℝ := Matrix.of fun l k => c l (σ k)
  have hw : ∑ i, ∑ k, (W i k)^2 ≤ ε^2 * Fintype.card I :=
    (Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun k => (E i j k)^2)).le.trans hj
  have hz : (L * T).rank ≤ R := by
    simpa only [Fintype.card_fin] using
      (Matrix.rank_mul_le_left L T).trans (Matrix.rank_le_card_width L)
  refine ⟨W,hw,rank_residual_minor hm hd U V (L*T) W (fun i k => ha i j (σ k)) hz ?_⟩
  ext i k
  simpa [L,T,V,W,Matrix.mul_apply,Matrix.one_apply,hσ] using h i j (σ k)

/-- Exact lifting needs at least as many products as the order of the group. -/
theorem multi_exact_lower (hm : 2 ≤ m)
    (hf : MultiFeasible (fun i j : I => i+j) m R d 0) : Fintype.card I ≤ R := by
  obtain ⟨W,hw,s,hs,r,c,hv⟩ := multi_minor hm hf
  by_contra! h
  have hs' : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp (by omega)
  have hz : W = 0 := by
    ext i k
    have h₁ := Finset.single_le_sum (f := fun j => ∑ l, (W j l)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h₂ := Finset.single_le_sum (f := fun j => (W i j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have hz' := h₂.trans (h₁.trans hw)
    simpa using hz'
  have hzero : W.submatrix r c = 0 := by rw [hz]; rfl
  rw [hzero,Matrix.det_zero hs',abs_zero,mul_zero] at hv
  exact not_le.mpr zero_lt_one hv

/-- The volume of a residual minor bounds the common denominator of the sum. -/
theorem multi_log_lower (hm : 2 ≤ m) (he : 0 < ε) (hu : ε ≤ 1)
    (hf : MultiFeasible (fun i j : I => i+j) m R d ε) :
    ((Fintype.card I:ℝ) - R) * Real.log ε⁻¹ - R/2 ≤ R * Real.log d := by
  obtain ⟨W,hw,s,hs,r,c,hv⟩ := multi_minor hm hf
  exact rank_residual_log_bound hf.1 he hu W hw hs r c hv

/-- When the group order is R times n the lower bound has integer exponent n−1,
including the endpoint n=1. -/
theorem multi_lower {n : ℕ} (hR : 0 < R) (hn : Fintype.card I = R*n)
    (hm : 2 ≤ m) (he : 0 < ε) (hu : ε ≤ 1)
    (hf : MultiFeasible (fun i j : I => i+j) m R d ε) :
    (1:ℝ)/2 ≤ (d:ℝ)*ε^(n-1) := by
  have hd := hf.1
  have hn' : 1 ≤ n := Nat.pos_of_mul_pos_left (hn ▸ Fintype.card_pos (α := I))
  have hlog := multi_log_lower hm he hu hf
  rw [hn,Nat.cast_mul,Real.log_inv] at hlog
  have htwo : 1/2 ≤ Real.log 2 := by
    have h₀ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h₀
    linarith only [h₀]
  rw [← Real.log_le_log_iff (by norm_num) (by positivity),
    Real.log_div (by norm_num) (by norm_num),Real.log_one,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_sub hn',Nat.cast_one]
  have hR' : (0:ℝ) < R := by positivity
  apply le_of_mul_le_mul_left _ hR'
  linarith only [hlog,mul_le_mul_of_nonneg_left htwo hR'.le]

end TongWorld.ArithmeticCuts
