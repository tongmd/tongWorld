import TongWorld.BlockCosts
import TongWorld.MixedUpper

/-! # Feasible denominators at the first two energy levels -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    {s R m d : ℕ} {ε : ℝ}

private theorem level_upper {e : I ↪ Entries A} {E : Entries A → ℝ}
    (hE : (∑ x, E x ^ 2) ≤ ε^2 * ∑ x, supportTensor e x ^ 2) :
    (d:ℝ)^2 * (∑ x, E x ^ 2) ≤ (d:ℝ)^2 * ε^2 * Fintype.card I := by
  rw [support_energy] at hE
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hE (sq_nonneg _)

private theorem level_lower {b N : ℝ} (hd : 0 < d) (h : b ≤ (d:ℝ)^2 * ε^2 * N) :
    b / (d:ℝ)^2 ≤ ε^2 * N := by
  rw [div_le_iff₀ (by positivity), mul_comm (ε^2 * N), ← mul_assoc]
  exact h

private theorem admit_cp {T : Entries A → ℝ} {P : (Entries A → ℝ) → Prop}
    (hp : ∀ Z, CPBound R Z → P Z) (hf : TensorFeasible T (CPBound R) m d ε) :
    TensorFeasible T P m d ε := by
  obtain ⟨hd,B,G,Z,E,hz,ha,h,hE⟩ := hf
  exact ⟨hd,B,G,Z,E,hp Z hz,ha,h,hE⟩

variable (e : I ↪ Entries A) (C D W : V → Prop)
    (hc : Separates e C) (hi : IndependentBlock e C D)
    (hj : IndependentBlock e C W) (hk : IndependentBlock e D W)
    (hn : Fintype.card I = s + R) (hs : 0 < s)

section Signed

variable (hr : s ≤ R) (hm : 2 ≤ m) (hd : 0 < d)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R)
    (hz' : ∀ Z, P Z → (tabulate D Z).rank ≤ R)

include hc hi hn hs hr hm hd hp hz hz' in
/-- Below twice the integral lower bound, two blocks meeting only on
the support force a single sign modulo the entire modulus. -/
theorem two_cut_signed_iff (hlo : (s:ℝ) ≤ (d:ℝ)^2 * ε^2 * Fintype.card I)
    (hhi : (d:ℝ)^2 * ε^2 * Fintype.card I < 2*(s:ℝ)) :
    TensorFeasible (supportTensor e) P m d ε ↔
      (m:ℤ) ∣ (d:ℤ)-1 ∨ (m:ℤ) ∣ (d:ℤ)+1 := by
  constructor
  · rintro ⟨_,B,G,Z,E,hP,ha,h,hE⟩
    by_contra hb
    have hg := two_cut_energy_gap e C D hc hi hn hm hd hb B G Z E (hz Z hP) (hz' Z hP) ha h
    exact (not_le_of_gt hhi) (hg.trans (level_upper hE))
  · intro hres
    exact admit_cp hp (support_signed_upper e hn hs hr hm hd hres (level_lower hd hlo))

end Signed

variable (hr : 2*s ≤ R) (hm : 2 ≤ m) (hd : 0 < d)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R)
    (hz' : ∀ Z, P Z → (tabulate D Z).rank ≤ R)
    (hz'' : ∀ Z, P Z → (tabulate W Z).rank ≤ R)

include hc hi hn hs hr hm hd hp hz hz'

/-- At the second level each prime power may choose its own sign.
Two cuts suffice if the modulus does not divide the denominator. -/
theorem two_cut_mixed_iff (h0 : ¬ m ∣ d)
    (hlo : 2*(s:ℝ) ≤ (d:ℝ)^2 * ε^2 * Fintype.card I)
    (hhi : (d:ℝ)^2 * ε^2 * Fintype.card I < 3*(s:ℝ)) :
    TensorFeasible (supportTensor e) P m d ε ↔ m ∣ Nat.lcm (d-1) (d+1) := by
  constructor
  · rintro ⟨_,B,G,Z,E,hP,ha,h,hE⟩
    by_contra hl
    have hg := two_cut_third_level e C D hc hi hn hm hd hl B G Z E
      (hz Z hP) (hz' Z hP) ha h h0
    exact (not_le_of_gt hhi) (hg.trans (level_upper hE))
  · intro hl
    exact admit_cp hp (mixed_upper e hn hs hr hm hd hl (level_lower hd hlo))

include hj hk hz'' in
/-- A third block removes the divisibility restriction below three
units per missing rank and extends the other cases up to four. -/
theorem three_cut_mixed_iff (hlo : 2*(s:ℝ) ≤ (d:ℝ)^2 * ε^2 * Fintype.card I)
    (hhi : (d:ℝ)^2 * ε^2 * Fintype.card I < 3*(s:ℝ) ∨
      (¬ m ∣ d ∧ (d:ℝ)^2 * ε^2 * Fintype.card I < 4*(s:ℝ))) :
    TensorFeasible (supportTensor e) P m d ε ↔ m ∣ Nat.lcm (d-1) (d+1) := by
  constructor
  · rintro ⟨_,B,G,Z,E,hP,ha,h,hE⟩
    by_contra hl
    have hg := three_cut_gap e C D W hc hi hj hk hn hm hd hl B G Z E
      (hz Z hP) (hz' Z hP) (hz'' Z hP) ha h
    rcases hhi with h3 | ⟨h0,h4⟩
    · exact (not_le_of_gt h3) (hg.1.trans (level_upper hE))
    · exact (not_le_of_gt h4) ((hg.2 h0).trans (level_upper hE))
  · intro hl
    exact admit_cp hp (mixed_upper e hn hs hr hm hd hl (level_lower hd hlo))

end TongWorld.ArithmeticCuts
