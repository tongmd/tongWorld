import Mathlib.Data.Nat.Factorization.PrimePow

/-! # Prime-power obstructions to small diagonal errors -/

namespace TongWorld.ArithmeticCuts

/-- No integer closer to zero than both neighboring representatives
of the residue of `d` can represent that residue. -/
theorem neighbor_distance {m d q : ℕ} (hq : q ≤ min d (m-d)) (x : ℤ)
    (hx : x.natAbs < q) : ¬ m ∣ ((d:ℤ)-x).natAbs := by
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- If the denominator shares the prime of the modulus, the product
modulus contains one further power of that prime. This raises the
distance bound to the full denominator. -/
theorem power_divisor {m d : ℕ} (hm : IsPrimePow m) (hd : 0 < d)
    (hlt : d < m) (hc : ¬ Nat.Coprime m d) :
    ∃ b : ℕ, IsPrimePow b ∧ b ∣ m*d ∧
      ∀ x : ℤ, x.natAbs < d → ¬ b ∣ ((d:ℤ)-x).natAbs := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff m).mp hm
  have hpd : p ∣ d := hp.dvd_iff_not_coprime.mpr fun h => hc (h.pow_left k)
  refine ⟨p^k*p, (isPrimePow_nat_iff _).mpr ⟨p,k+1,hp,Nat.succ_pos _,pow_succ _ _⟩,
    Nat.mul_dvd_mul_left _ hpd, neighbor_distance ?_⟩
  have hlarge : d*2 ≤ p^k*p := calc
    d * 2 ≤ d * p := (Nat.mul_le_mul_left_iff hd).mpr hp.two_le
    _ ≤ p^k*p := Nat.mul_le_mul_right p hlt.le
  omega

end TongWorld.ArithmeticCuts
