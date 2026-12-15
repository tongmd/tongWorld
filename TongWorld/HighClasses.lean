import TongWorld.HighUpper
import TongWorld.AxesClasses

/-! # Exact exponents in the first three ranks -/

namespace TongWorld.ArithmeticCuts
variable {n p t R M r : ℕ} [NeZero n]

/-- When the signed split reaches the two-kernel bound, it gives the
exact exponent in every unit class. -/
theorem high_matching (hp : p.Prime) (hn : n=p^t) (hr : 0 < R)
    (hl : unitLevel n R < n) (hs : 4*n ≤ 2*R + 3*unitLevel n R + 2)
    (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n p R M r (unitLevel n R) := by
  have hR : R ≤ unitLevel n R := le_max_left _ _
  have h := NeZero.pos n
  exact koszul_class_of_bounds hp.two_le dvd_rfl hM hL hu hr
    ⟨n,by positivity,fun _ hd he hf =>
      block_unit_bound hp hn dvd_rfl hp.two_le hd (hR.trans_lt hl) he hf⟩
    (high_upper hp hn hr hR hl hs hM r)

/- The only prime powers strictly between three and seven are four and five. -/
omit [NeZero n] in
private theorem high_not_six (hp : p.Prime) (hn : n=p^t) : n ≠ 6 := by
  intro h
  have h₂ : 2 ∣ p^t := by rw [← hn,h]; decide
  have h₃ : 3 ∣ p^t := by rw [← hn,h]; decide
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow h₂)
  have he' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow h₃)
  omega

/-- All progression moduli, including valuations strictly between zero
and the full precision of M, at rank three. -/
theorem high_three (hp : p.Prime) (hn : n=p^t) (h : 3 < n) (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p 3 M r
      (if p ∣ M ∧ ¬ p ∣ r then (if 7 ≤ n then n else n-1) else max 3 (n-3)) := by
  split_ifs with hu hb
  · exact axes_growth hp hn (by decide) (by norm_num; omega) hp.two_le dvd_rfl hM hu.1 hu.2
  · have he : unitLevel n 3 = n-1 := by unfold unitLevel; omega
    have := high_not_six hp hn
    rw [← he]
    exact high_matching hp hn (by decide) (by omega) (by omega) hM hu.1 hu.2
  · exact seed_char_growth hp hn (by decide) h hM hu

theorem high_two (hp : p.Prime) (hn : n=p^t) (h : 2 < n) (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p 2 M r
      (if p ∣ M ∧ ¬ p ∣ r then (if 4 ≤ n then n else 2) else max 2 (n-2)) := by
  split_ifs with hu hb
  · exact axes_growth hp hn (by decide) (by norm_num; omega) hp.two_le dvd_rfl hM hu.1 hu.2
  · have he : unitLevel n 2 = 2 := by unfold unitLevel; omega
    have hg := high_matching hp hn (R:=2) (by decide) (by omega) (by omega) hM hu.1 hu.2
    rwa [he] at hg
  · exact seed_char_growth hp hn (by decide) h hM hu

theorem high_one (hp : p.Prime) (hn : n=p^t) (h : 1 < n) (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p 1 M r (if p ∣ M ∧ ¬ p ∣ r then n else n-1) := by
  split_ifs with hu
  · have h' := NeZero.pos n
    have he : unitLevel n 1 = n := by unfold unitLevel; omega
    refine koszul_class_of_bounds hp.two_le dvd_rfl hM hu.1 hu.2 Nat.one_pos
      ⟨n,by positivity,?_⟩ (block_class_upper hp.two_le Nat.one_pos h hM r)
    intro d ε _ hd hε hf
    simpa only [he] using block_unit_bound hp hn dvd_rfl hp.two_le hd h hε hf
  · rw [← max_eq_right (by omega : 1 ≤ n-1)]
    exact seed_char_growth hp hn Nat.one_pos h hM hu

end TongWorld.ArithmeticCuts
