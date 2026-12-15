import TongWorld.KoszulGrowth
import TongWorld.WindowRecords
import TongWorld.BlockBaseline
import TongWorld.BlockGap

/-! # A two-product test for all classes modulo a squarefree progression -/

namespace TongWorld.ArithmeticCuts
open Filter Topology
variable {p n t m M r : ℕ} [NeZero n]

/-- Either the progression forces a unit or it contains denominators
divisible by the full p-part of its modulus. Only intermediate valuations
are excluded. -/
theorem koszul_classes (hp : p.Prime) (hn : n=p^t) (hn' : 4 ≤ n)
    (hm : 2 ≤ m) (hM : 0 < M) (hc : p ∣ r → p ∣ m → ¬ p ∣ M / Nat.gcd M r) :
    ClassGrowth n m 2 M r
      (if p ∣ m ∧ p ∣ M ∧ ¬ p ∣ r then n else cycleLevel n m 2) := by
  split_ifs with h
  · exact koszul_growth hp hn hn' hm h.1 hM h.2.1 h.2.2
  apply residue_class_growth hm (by decide) (by omega) hM
  refine Nat.coprime_of_dvd fun q hq hd hqM => ?_
  have hqn := hd.trans (Nat.gcd_dvd_left n m)
  rw [hn] at hqn
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqn)
  subst q
  have hpm := hd.trans (Nat.gcd_dvd_right n m)
  have hL : p ∣ M := hqM.trans ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left M r)).symm⟩
  exact h ⟨hpm,hL,fun hpr => hc hpr hpm hqM⟩

theorem koszul_simple_modulus (hp : p.Prime) (hn : n=p^t) (hn' : 4 ≤ n)
    (hm : 2 ≤ m) (hM : 0 < M) (hs : ¬ p^2 ∣ M) (r : ℕ) :
    ClassGrowth n m 2 M r
      (if p ∣ m ∧ p ∣ M ∧ ¬ p ∣ r then n else cycleLevel n m 2) := by
  apply koszul_classes hp hn hn' hm hM
  intro hpr _ h
  have hd : p ∣ M := h.trans ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left M r)).symm⟩
  apply hs
  rw [sq]
  exact (mul_dvd_mul h (Nat.dvd_gcd hd hpr)).trans
    (dvd_of_eq (Nat.div_mul_cancel (Nat.gcd_dvd_left M r)))

/-- At correction modulus p the two exponents differ by exactly one. -/
theorem koszul_prime_classes (hp : p.Prime) (hn : n=p^t) (hn' : 4 ≤ n) (r : ℕ) :
    ClassGrowth n p 2 p r (if p ∣ r then n-2 else n) := by
  have h : ¬ p^2 ∣ p := by
    intro h
    have := Nat.le_of_dvd hp.pos h
    have := hp.two_le
    nlinarith
  have hk := koszul_simple_modulus hp hn hn' hp.two_le hp.pos h r
  rw [block_baseline_level hp hn (by decide) (by omega),max_eq_right (by omega)] at hk
  by_cases hd : p ∣ r <;> simpa [hd] using hk

end TongWorld.ArithmeticCuts
