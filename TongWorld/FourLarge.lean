import TongWorld.FourNineBank
import TongWorld.FourElevenBank
import TongWorld.FourDetect
import TongWorld.TriThreshold
import TongWorld.AxesGrowth
import TongWorld.SeedPrime

/-! # Full unit exponents at rank four from order eight onwards -/

namespace TongWorld.ArithmeticCuts
open TriCut

variable {n p t m M r : ℕ} [NeZero n]

/-- For prime-power periods below twelve, the three template banks
cover every possibility. Larger orders use the general axes bound. -/
theorem four_large_lower (hp : p.Prime) (hn : n=p^t) (hb : 8 ≤ n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m 4 d ε →
      1 ≤ (d:ℝ)^4 * (B*ε)^n := by
  by_cases h : 12 ≤ n
  · exact axes_lower hp hn (by decide) h
  have h10 : n ≠ 10 := by
    intro he
    have h₂ : 2 ∣ p^t := by rw [← hn,he]; decide
    have h₅ : 5 ∣ p^t := by rw [← hn,he]; decide
    have h₅' : Nat.Prime 5 := by decide
    have hx := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h₂)
    have hy := (Nat.prime_dvd_prime_iff_eq h₅' hp).mp (h₅'.dvd_of_dvd_pow h₅)
    omega
  letI : Fact p.Prime := ⟨hp⟩
  apply tri_full_lower hn
  intro U V hs h₁ _ h₂ _ h₃ _
  rcases (show n = 8 ∨ n = 9 ∨ n = 11 by omega) with rfl|rfl|rfl
  · exact four_detect hs h₁ h₂ h₃
  · exact FourNine.detect hs h₁ h₂ h₃
  · exact FourEleven.detect hs h₁ h₂ h₃

/-- Each unit progression has exponent n/4 whenever the correction
modulus is divisible by the prime below the period. -/
theorem four_large_growth (hp : p.Prime) (hn : n=p^t) (hb : 8 ≤ n)
    (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n m 4 M r n := by
  obtain ⟨B,hB,h⟩ := four_large_lower hp hn hb
  exact koszul_class_of_bounds hm hd hM hL hu (by decide) ⟨B,hB,h⟩
    (block_class_upper hm (by decide) (by omega) hM r)

/-- At correction modulus p the two exponents differ by exactly one. -/
theorem four_large_classes (hp : p.Prime) (hn : n=p^t) (hb : 8 ≤ n)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p 4 M r (if p ∣ M ∧ ¬ p ∣ r then n else n-4) := by
  split_ifs with hu
  · exact four_large_growth hp hn hb hp.two_le dvd_rfl hM hu.1 hu.2
  rw [← max_eq_right (by omega : 4 ≤ n-4)]
  exact seed_char_growth hp hn (by decide) (by omega) hM hu

end TongWorld.ArithmeticCuts
