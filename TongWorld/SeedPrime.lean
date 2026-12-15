import TongWorld.SeedClass
import TongWorld.BlockBaseline

/-! # Progressions at a prime or prime-power period -/

namespace TongWorld.ArithmeticCuts

variable {n p t m R M r : ℕ} [NeZero n]

omit [NeZero n] in
private theorem seed_primary {a : ℕ} (hp : p.Prime) (hn : n=p^t) (ha : a ∣ n)
    (ha' : a ∣ m) (hm : ¬ p^2 ∣ m) : a ∣ p := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (hn ▸ ha)
  rw [hi] at ha' ⊢
  have hh : i ≤ 1 := by
    by_contra! h
    exact hm ((pow_dvd_pow p h).trans ha')
  simpa using pow_dvd_pow p hh

/-- The progression can specify a single copy of p even at very
high precision when p occurs simply in the correction modulus. -/
theorem seed_primary_growth (hp : p.Prime) (hn : n=p^t) (hm : 2 ≤ m) (hm' : ¬ p^2 ∣ m)
    (hr : 0 < R) (hR : R < n) (hM : 0 < M)
    (hu : ¬ (p ∣ m ∧ p ∣ M ∧ ¬ p ∣ r)) :
    ClassGrowth n m R M r (cycleLevel n m R) := by
  refine seed_simple_growth hm hr hR hM ?_ ?_
  · have hd := seed_primary hp hn (Nat.gcd_dvd_left n m) (Nat.gcd_dvd_right n m) hm'
    rcases (Nat.dvd_prime hp).mp ((Nat.gcd_dvd_left (Nat.gcd n m) M).trans hd) with h|h
    · rw [h]; exact one_dvd _
    have h₁ := (Nat.gcd_dvd_left (Nat.gcd n m) M).trans (Nat.gcd_dvd_right n m)
    have h₂ := Nat.gcd_dvd_right (Nat.gcd n m) M
    rw [h] at h₁ h₂ ⊢
    exact not_not.mp fun h₃ => hu ⟨h₁,h₂,h₃⟩
  · intro q hq hqn _
    rw [hn] at hqn
    rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqn)]

theorem seed_char_growth (hp : p.Prime) (hn : n=p^t) (hr : 0 < R) (hR : R < n)
    (hM : 0 < M) (hu : ¬ (p ∣ M ∧ ¬ p ∣ r)) :
    ClassGrowth n p R M r (max R (n-R)) := by
  rw [← block_baseline_level hp hn hr hR]
  exact seed_primary_growth hp hn hp.two_le
    (Nat.not_dvd_of_pos_of_lt hp.pos (by
      simpa using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < (2 : ℕ))))
    hr hR hM (fun h => hu h.2)

/-- At prime order the stronger correction moduli have free degree n−1.
A geometric sum then accommodates every progression allowing n. -/
theorem seed_prime_order (hn : n.Prime) (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n)
    (hM : 0 < M) (hu : ¬ (n ∣ m ∧ n ∣ M ∧ ¬ n ∣ r)) :
    ClassGrowth n m R M r (cycleLevel n m R) := by
  by_cases hs : n^2 ∣ m
  · have hd := (dvd_pow_self n (by decide : (2 : ℕ) ≠ 0)).trans hs
    have hl : cycleLevel n m R = n-1 := by
      rw [cycle_level_prime hn hm hr hR,primeLevel,if_pos hs]
    refine residue_divisor_growth hm hr hR hM Nat.one_pos (one_dvd n) hr hl.ge ?_
    rw [Nat.div_one]
    have hd' := (Nat.gcd_dvd_left (supportedOrder n m) M).trans (Nat.gcd_dvd_left n (m^n))
    rcases (Nat.dvd_prime hn).mp hd' with h|h
    · rw [h]; exact one_dvd _
    have h' := Nat.gcd_dvd_right (supportedOrder n m) M
    rw [h] at h' ⊢
    exact not_not.mp fun he => hu ⟨hd,h',he⟩
  exact seed_primary_growth hn (pow_one n).symm hm hs hr hR hM hu

end TongWorld.ArithmeticCuts
