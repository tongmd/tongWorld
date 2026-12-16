import TongWorld.ElevenFive
import TongWorld.PencilClasses
import TongWorld.FourLarge

/-! # Sharp unit exponents through rank five -/

namespace TongWorld.ArithmeticCuts

variable {p n e R m L a : ℕ} [NeZero n]

omit [NeZero n] in
theorem no_mixed_order (hp : p.Prime) (hn : n = p^e) {q : ℕ} (hq : q.Prime)
    (hne : q ≠ 2) (h₂ : 2 ∣ n) (hd : q ∣ n) : False := by
  rw [hn] at h₂ hd
  have hx := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h₂)
  have hy := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  exact hne (hy.trans hx.symm)

theorem small_rank_growth (hp : p.Prime) (hn : n=p^e) (hr : 2 ≤ R) (hR : R ≤ 5)
    (hb : 2*R ≤ n) (hm : 2 ≤ m) (hd : p ∣ m)
    (hL : 0 < L) (hM : p ∣ L) (hu : ¬ p ∣ a) :
    ClassGrowth n m R L a n := by
  by_cases ht : 3*R ≤ n+2
  · exact pencil_growth hp hn hr ht hm hd hL hM hu
  by_cases hf : R = 4
  · subst R
    exact four_large_growth hp hn (by omega) hm hd hL hM hu
  have he : n = 6 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases he with h|h|h|h
  · exact False.elim (no_mixed_order hp hn (by decide : Nat.Prime 3) (by decide)
      (by rw [h]; decide) (by rw [h]; decide))
  · exact False.elim (no_mixed_order hp hn (by decide : Nat.Prime 5) (by decide)
      (by rw [h]; decide) (by rw [h]; decide))
  · have h₁ : 11 ∣ p^e := by rw [← hn,h]
    have he' := (Nat.prime_dvd_prime_iff_eq Nat.prime_eleven hp).mp
      (Nat.prime_eleven.dvd_of_dvd_pow h₁)
    have h₅ : R = 5 := by omega
    subst p R
    obtain rfl := h
    obtain ⟨B,hB,hh⟩ := five_eleven_lower
    exact koszul_class_of_bounds hm hd hL hM hu (by decide)
      ⟨B,hB,hh⟩ (block_class_upper hm (by decide) (by decide) hL a)
  · exact False.elim (no_mixed_order hp hn (by decide : Nat.Prime 3) (by decide)
      (by rw [h]; decide) (by rw [h]; decide))

end TongWorld.ArithmeticCuts
