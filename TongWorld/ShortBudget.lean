import TongWorld.DoubleEnergy

/-! # A finite search range below the signed denominator budget -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

private theorem scaled_energy {s N : ℕ} {ε : ℝ} (hn : 0 < N) (he : 0 < ε) :
    (Real.sqrt ((s:ℝ)/N) / ε)^2 * (ε^2*N) = s := by
  rw [div_pow, Real.sq_sqrt (by positivity), ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]

private theorem negative_budget {s N m k : ℕ} {ε : ℝ} (hs : 0 < s)
    (hn : 0 < N) (he : 0 < ε)
    (hscale : Real.sqrt ((s:ℝ)/N) / ε ≤ (k:ℝ)*m-1) :
    roundedBudget m s N ε false ≤ k*m-1 := by
  have hk : 1 < k*m := by
    have hpos : 0 < Real.sqrt ((s:ℝ)/N) / ε := by positivity
    exact_mod_cast sub_pos.mp (hpos.trans_le hscale)
  have hk' : 0 < k*m-1 := by omega
  unfold roundedBudget
  apply Nat.sInf_le
  refine ⟨hk',?_,Or.inr (Or.inl ?_)⟩
  · have hle : Real.sqrt ((s:ℝ)/N) / ε ≤ ((k*m-1:ℕ):ℝ) := by
      rwa [Nat.cast_sub hk.le, Nat.cast_mul, Nat.cast_one]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact (scaled_energy (s := s) hn he).symm.le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hle 2) (by positivity))
  · refine ⟨k,?_⟩
    rw [Nat.cast_sub hk.le]
    push_cast
    ring

/-- Before uniform rounding applies, the negative unit residue at
3m−1 already meets the tolerance. -/
theorem short_budget {s N m : ℕ} {ε : ℝ} (hm : 2 ≤ m) (hs : 0 < s)
    (hn : 0 < N) (he : 0 < ε)
    (hu : Real.sqrt ((s:ℝ)/N) / ε < 3*(m:ℝ) / Real.sqrt 2) :
    roundedBudget m s N ε false ≤ 3*m-1 := by
  have hroot : 3 / Real.sqrt 2 ≤ (5:ℝ)/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  apply negative_budget hs hn he
  push_cast
  refine hu.le.trans ?_
  rw [mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right hroot (Nat.cast_nonneg m)).trans
    (by linarith only [hm'])

/-- A smaller candidate either precedes the residue m−1 or has less
than four units of allowed energy per missing rank. -/
theorem short_energy {s N m d : ℕ} {ε : ℝ} (hm : 2 ≤ m) (hs : 0 < s)
    (hn : 0 < N) (he : 0 < ε) (hdlt : d < roundedBudget m s N ε false) :
    d ≤ m-2 ∨ (d:ℝ)^2 * (ε^2*N) < 4*s := by
  let u := Real.sqrt ((s:ℝ)/N) / ε
  by_cases h : u ≤ (m:ℝ)-1
  · have hle := negative_budget (m := m) (k := 1) hs hn he
      (by simpa only [Nat.cast_one, one_mul] using h)
    left
    omega
  right
  have hd : (d:ℝ)+1 < u + m := by
    rw [← Nat.cast_add_one]
    exact (Nat.cast_le.mpr hdlt).trans_lt (roundedBudget_lt hm hs hn he false)
  have hdu : (d:ℝ) < 2*u := by linarith only [hd, lt_of_not_ge h]
  calc
    _ < (2*u)^2 * (ε^2*N) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hdu (by positivity) (by decide)) (by positivity)
    _ = 4*s := by
      rw [mul_pow, mul_assoc, show u^2 * (ε^2*N) = s from scaled_energy hn he]
      norm_num

/-- A feasible denominator improving on the signed budget must appear
among the first 3m−2 positive integers, independently of the tolerance. -/
theorem short_candidate {V I : Type*} {A : V → Type*}
    [Fintype V] [∀ v, Fintype (A v)] [Fintype I] {s R m d : ℕ} {ε : ℝ}
    (e : I ↪ Entries A) (C D : V → Prop)
    (hc : Separates e C) (hi : IndependentBlock e C D)
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R)
    (hz' : ∀ Z, P Z → (tabulate D Z).rank ≤ R) (he : 0 < ε)
    (hdlt : d < roundedBudget m s (Fintype.card I) ε false)
    (hf : TensorFeasible (supportTensor e) P m d ε) : d ≤ 3*m-2 := by
  rcases lt_or_ge (Real.sqrt ((s:ℝ)/Fintype.card I) / ε) (3*(m:ℝ) / Real.sqrt 2)
    with hu | hu
  · have hshort := short_budget hm hs (by omega) he hu
    omega
  · rw [← two_cut_exact_rounding e C D hc hi hn hm hs hr P hp hz hz' he hu false] at hdlt
    apply (not_le_of_gt hdlt _).elim
    unfold tensorMinimum
    exact Nat.sInf_le ⟨hf, by simp⟩

end TongWorld.ArithmeticCuts
