import TongWorld.TriSeven
import TongWorld.FourEight

/-! # A rounded formula for the unit exponent in several rank ranges -/

namespace TongWorld.ArithmeticCuts

/-- The least numerator allowed by the signed split, capped by the
full period. -/
def splitLevel (n R : ℕ) : ℕ := max R (min n ((4*n-2*R)/3))

variable {p n e R M r : ℕ} [NeZero n]

/-- Every prime-power cycle admits this upper bound in all progressions. -/
theorem split_level_upper (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hM : 0 < M) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ)^R * ε^(splitLevel n R) ≤ B := by
  by_cases h : splitLevel n R = n
  · rw [h]
    exact block_class_upper hp.two_le hr hR hM r
  unfold splitLevel at *
  exact high_upper hp hn hr (by omega) (by omega) (by omega) hM r

private theorem split_fixed (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hb : R + R^2 / 2 ≤ n) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n p R M r (splitLevel n R) := by
  by_cases he : R = 1
  · subst R
    have hl : splitLevel n 1 = n := by unfold splitLevel; omega
    simpa only [hl,if_pos (And.intro hL hu)] using high_one hp hn hR hM r
  have h₂ : 2 ≤ R := by omega
  have hs : 2*R ≤ R^2 := by rw [sq]; exact Nat.mul_le_mul_right _ h₂
  rw [show splitLevel n R = n by unfold splitLevel; omega]
  exact axes_growth hp hn h₂ hb hp.two_le dvd_rfl hM hL hu

private theorem split_last (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hb : 4*n ≤ 5*R+2) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n p R M r (splitLevel n R) := by
  have he : unitLevel n R = R := by unfold unitLevel; omega
  have hl : splitLevel n R = R := by unfold splitLevel; omega
  simpa only [he,hl] using high_matching hp hn hr (by omega) (by omega) hM hL hu

/-- This single formula is sharp for every rank up to order eight,
for the first three ranks in all orders, at sufficiently large order
for each rank and at the high ranks covered by the signed split. -/
theorem split_classes (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 8 ∨ R ≤ 3 ∨ R + R^2 / 2 ≤ n ∨ 4*n ≤ 5*R+2)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p R M r (if p ∣ M ∧ ¬ p ∣ r then splitLevel n R else max R (n-R)) := by
  split_ifs with h
  case neg => exact seed_char_growth hp hn hr hR hM h
  by_cases hl : 4*n ≤ 5*R+2
  · exact split_last hp hn hr hR hl hM h.1 h.2
  by_cases hb : R + R^2 / 2 ≤ n
  · exact split_fixed hp hn hr hR hb hM h.1 h.2
  have hbig : 3 ≤ R := by
    by_contra! he
    interval_cases R <;> norm_num at hb <;> omega
  have hsix : n ≠ 6 := by
    intro he
    have h₂ : 2 ∣ p^e := by rw [← hn,he]; decide
    have h₃ : 3 ∣ p^e := by rw [← hn,he]; decide
    have hx := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.prime_two.dvd_of_dvd_pow h₂)
    have hy := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h₃)
    omega
  by_cases ht : R = 3
  · subst R
    have hn' : n = 5 := by norm_num at hb; omega
    have hlev : splitLevel n 3 = n-1 := by rw [hn']; decide
    simpa only [if_pos h,if_neg (show ¬7 ≤ n by omega),hlev] using
      high_three hp hn hR hM r
  have hsmall : n = 7 ∨ n = 8 := by omega
  rcases hsmall with hn'|hn'
  · have hd : 7 ∣ p^e := by rw [← hn,hn']
    have h₇ : Nat.Prime 7 := by decide
    have he := (Nat.prime_dvd_prime_iff_eq h₇ hp).mp (h₇.dvd_of_dvd_pow hd)
    subst p
    have he' : splitLevel n R = 6 := by unfold splitLevel; omega
    rw [he']
    obtain rfl := hn'
    simpa only [if_pos h] using tri_seven_classes (by omega : 4 ≤ R) (by omega) hM r
  · have hd : 2 ∣ p^e := by rw [← hn,hn']; decide
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.prime_two.dvd_of_dvd_pow hd)
    subst p
    obtain rfl := hn'
    have hx : splitLevel 8 R = eightLevel R M r := by
      unfold splitLevel eightLevel
      rw [if_pos h]
      split_ifs <;> omega
    rw [hx]
    exact eight_all_classes hr hR hM r

end TongWorld.ArithmeticCuts
