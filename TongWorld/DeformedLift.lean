import TongWorld.MergePrecision

/-! # Separate CRT lifts for a deformed rank-one approximation -/

namespace TongWorld.ArithmeticCuts

private theorem deformed_two {M D : ℤ} (hc : IsCoprime M D) (a b : ℤ) :
    ∃ v : ℤ, v ≡ a [ZMOD M] ∧ v ≡ b [ZMOD D] := by
  obtain ⟨s,t,h⟩ := hc
  refine ⟨a + s*M*(b-a), Int.modEq_iff_dvd.mpr ⟨-s*(b-a),by ring⟩,
    Int.modEq_iff_dvd.mpr ⟨t*(b-a),?_⟩⟩
  linear_combination (a-b)*h

private theorem deformed_fraction {b : ℕ} {D : ℤ} (hb : 0 < b) (hd : D ≠ 0) (a : ℤ) :
    (a:ℝ)/((b:ℝ)*D) = ((D.sign*a:ℤ):ℝ)/(↑(b*D.natAbs:ℕ):ℝ) := by
  have hs : (D.sign:ℝ)*D = (D.natAbs:ℝ) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℝ) (Int.sign_mul_self (i := D))
  rw [Int.cast_mul,Nat.cast_mul]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [← hs]
  ring

/-- The numerator is constant modulo mb and a product modulo D.
Only the congruence of V modulo m is required in the first reduction. -/
theorem deformed_lift_feasible {I : Type*} [AddCommGroup I] [DecidableEq I] [Fintype I]
    {m b : ℕ} {D : ℤ} {ε : ℝ}
    (hc : IsCoprime ((m:ℤ)*b) D) (hb : 0 < b) (hd : D ≠ 0)
    (r q s : I → ℤ) (V : I → I → I → ℤ)
    (hr : ∀ i j k, (m:ℤ) ∣ (if i+j=k then D else 0) - V i j k)
    (hq : ∀ i j k, D ∣ V i j k - r i*q j*s k)
    (he : ∀ i j k, (Fintype.card I:ℝ)*|(V i j k:ℝ)/D - (1:ℝ)/b| ≤ ε) :
    MergeFeasible (fun i j : I => i+j) m (b*D.natAbs) ε := by
  choose u hu using fun i => deformed_two hc D (-(b:ℤ)*r i)
  choose v hv using fun j => deformed_two hc 1 (q j)
  choose w hw using fun k => deformed_two hc 1 (s k)
  have h (i j k : I) : (m:ℤ)*b*D ∣
      (b:ℤ)*((if i+j=k then D else 0)-V i j k)+D-u i*v j*w k := by
    apply hc.mul_dvd
    · have h₁ : (m:ℤ)*b ∣ D-u i*v j*w k := by
        simpa using (((hu i).1.mul (hv j).1).mul (hw k).1).dvd
      rw [add_sub_assoc]
      refine dvd_add ?_ h₁
      rw [mul_comm (m:ℤ)]
      exact mul_dvd_mul (dvd_refl _) (hr i j k)
    · obtain ⟨a,ha⟩ := (((hu i).2.mul (hv j).2).mul (hw k).2).dvd
      obtain ⟨t,ht⟩ := hq i j k
      rw [show (if i+j=k then D else 0) = (if i+j=k then 1 else 0)*D by split <;> simp]
      refine ⟨a + b*(if i+j=k then 1 else 0) + 1 - b*t,?_⟩
      linear_combination ha - b * ht
  choose G hG using h
  let E (i j k : I) := (V i j k:ℝ)/D - (1:ℝ)/b
  refine ⟨Nat.mul_pos hb (Int.natAbs_pos.mpr hd),fun i => u i,fun j => v j,
    fun k => (w k:ℝ)/((b:ℝ)*D),fun i j k => D.sign*(u i*v j*w k),G,E,?_,?_,?_⟩
  · intro i j k
    rw [← deformed_fraction hb hd,← mul_div_assoc,Int.cast_mul,Int.cast_mul]
  · intro i j k
    have h' := congrArg (Int.cast : ℤ → ℝ) (hG i j k)
    simp only [Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_add,Int.cast_mul,
      Int.cast_natCast] at h'
    dsimp only [E]
    field_simp
    by_cases h : i+j=k <;> simp only [h,if_true,if_false] at h' ⊢ <;>
      linear_combination -((b:ℝ)*D)*h'
  · have hn : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    have hle (i j k : I) : E i j k ^ 2 ≤ ε^2/(Fintype.card I:ℝ) := by
      apply (le_div_iff₀ (by linarith : 0 < (Fintype.card I:ℝ))).mpr
      have h₁ : (Fintype.card I:ℝ)*|E i j k| ≤ ε := he i j k
      have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
      rw [mul_pow,sq_abs] at h₂
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (by nlinarith only [hn] :
        (Fintype.card I:ℝ) ≤ (Fintype.card I:ℝ)^2) (sq_nonneg _)).trans h₂
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      Finset.sum_le_sum (fun k _ => hle i j k)))).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
    ring

end TongWorld.ArithmeticCuts
