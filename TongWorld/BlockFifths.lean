import TongWorld.BlockRank

/-! # Further bounds from the elementary divisor at the correction prime -/

namespace TongWorld.ArithmeticCuts
variable {R M p : ℕ}

/-- Away from seven the worst integer rounding in the odd case disappears. -/
theorem block_nonseven_growth (G : Type*) [Fintype G] [DecidableEq G] [AddCommGroup G]
    (hp : p.Prime) (ho : 2 < p) (hne : p ≠ 7) (hd : p ∣ Fintype.card G)
    (hl : 5*Fintype.card G ≤ 6*R) (hR : R < Fintype.card G)
    (hM : 0 < M) (r : ℕ) : SpacingGrowth G p R M r := by
  obtain ⟨t,K,inst,g,ht,⟨e⟩⟩ := block_prime_factor G hp hd
  have hq := ho.trans_le (Nat.le_self_pow ht.ne' p)
  have hne' : p^t ≠ 7 := by
    intro he
    have hd' : p ∣ 7 := he ▸ dvd_pow_self p ht.ne'
    exact hne ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hd')
  have hb : 6*blockRank (p^t) ≤ 5*p^t := by
    unfold blockRank
    omega
  exact fixed_lift_growth hp.two_le (by omega) hR hM
    (block_scaled_lift hp ht rfl hq e (by decide) hb hl)

/-- Every primary cyclic factor has size divisible by five, so the
construction has the exact budget ratio four fifths. -/
theorem block_five_growth (G : Type*) [Fintype G] [DecidableEq G] [AddCommGroup G]
    (hd : 5 ∣ Fintype.card G) (hl : 4*Fintype.card G ≤ 5*R)
    (hR : R < Fintype.card G) (hM : 0 < M) (r : ℕ) : SpacingGrowth G 5 R M r := by
  have hp : Nat.Prime 5 := by decide
  obtain ⟨t,K,inst,g,ht,⟨e⟩⟩ := block_prime_factor G hp hd
  have hq := Nat.le_self_pow ht.ne' 5
  have hb : 5*blockRank (5^t) = 4*5^t := by
    have := dvd_pow_self 5 ht.ne'
    unfold blockRank
    omega
  exact fixed_lift_growth hp.two_le (by omega) hR hM
    (block_scaled_lift hp ht rfl (by omega) e (by decide) hb.le hl)

end TongWorld.ArithmeticCuts
