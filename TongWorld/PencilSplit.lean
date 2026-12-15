import TongWorld.SplitLevel
import TongWorld.PencilGrowth
import TongWorld.FourLarge
import TongWorld.TriNine

/-! # A common level for small periods, low ranks and two linear regimes -/

namespace TongWorld.ArithmeticCuts

variable {p n e R M : ℕ} [NeZero n]

/-- Exact progression asymptotics in characteristic p. The split formula
holds throughout the first nine orders, the first four ranks, the linear
range from the pencil argument, and the high ranks of the signed split. -/
theorem pencil_split (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 9 ∨ R ≤ 4 ∨ 3*R ≤ n+2 ∨ 4*n ≤ 5*R+2)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p R M r (if p ∣ M ∧ ¬ p ∣ r then splitLevel n R else max R (n-R)) := by
  by_cases old : n ≤ 8 ∨ R ≤ 3 ∨ 4*n ≤ 5*R+2
  · exact split_classes hp hn hr hR (by omega) hM r
  split_ifs with h
  case neg => exact seed_char_growth hp hn hr hR hM h
  by_cases hb : 3*R ≤ n+2
  · rw [show splitLevel n R = n by unfold splitLevel; omega]
    exact pencil_growth hp hn (by omega) hb hp.two_le dvd_rfl hM h.1 h.2
  by_cases hfour : R = 4
  · subst R
    rw [show splitLevel n 4 = n by unfold splitLevel; omega]
    exact four_large_growth hp hn (by omega) hp.two_le dvd_rfl hM h.1 h.2
  have he : n = 9 := by omega
  have hd : 3 ∣ p^e := by rw [← hn,he]; decide
  have he' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow hd)
  subst p
  obtain rfl := he
  rw [show splitLevel 9 R = 8 by unfold splitLevel; omega]
  simpa only [if_pos h] using tri_nine_classes (by omega : 5 ≤ R) (by omega) hM r

end TongWorld.ArithmeticCuts
