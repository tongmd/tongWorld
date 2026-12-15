import TongWorld.BlockRank
import TongWorld.BlockKlein

/-! # Two-primary groups and the uniform prime bound -/

namespace TongWorld.ArithmeticCuts

variable {G K : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [Fintype K] [AddCommGroup K] {t p R M : ℕ}

theorem block_rank_two (ht : 2 ≤ t) :
    16*blockRank (2^t) ≤ 13*(2^t) := by
  by_cases h : 5 ≤ t
  · have : 32 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) h
    unfold blockRank
    omega
  · interval_cases t <;> decide

theorem block_two_factor (ht : 2 ≤ t) (e : G ≃+ ZMod (2^t) × K)
    (hl : 13*Fintype.card G ≤ 16*R) : FixedLift G 2 R := by
  have hq : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  exact block_scaled_lift Nat.prime_two (show 0 < t by omega) rfl (by omega) e
    (by decide) (block_rank_two ht) hl

theorem block_klein_factor (e : G ≃+ (ZMod 2 × ZMod 2) × K)
    (hl : 3*Fintype.card G ≤ 4*R) : FixedLift G 2 R := by
  classical
  have hc : Fintype.card G = 4 * Fintype.card K := by
    rw [Fintype.card_congr e.toEquiv,Fintype.card_prod,Fintype.card_prod,ZMod.card]
  exact fixed_lift_factor (by decide) e (by omega) block_klein_lift

/-- Two binary elementary divisors suffice even if neither has order four. -/
theorem block_binary_lift (G : Type*) [Fintype G] [DecidableEq G] [AddCommGroup G]
    (hd : 4 ∣ Fintype.card G) (hl : 13*Fintype.card G ≤ 16*R) :
    FixedLift G 2 R := by
  classical
  obtain ⟨t,K,inst,g,ht,⟨e⟩⟩ :=
    block_prime_factor G Nat.prime_two (dvd_trans (by decide : 2 ∣ 4) hd)
  by_cases ht' : 2 ≤ t
  · exact block_two_factor ht' e hl
  have : t = 1 := by omega
  subst t
  rw [pow_one] at e
  have hc : Fintype.card G = 2*Fintype.card K := by
    rw [Fintype.card_congr e.toEquiv,Fintype.card_prod,ZMod.card]
  rw [hc] at hd
  have hdK : 2 ∣ Fintype.card K := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hd
  obtain ⟨u,J,instJ,gJ,hu,⟨f⟩⟩ := block_prime_factor K Nat.prime_two hdK
  let a := e.trans ((AddEquiv.refl _).prodCongr f)
  by_cases hu' : 2 ≤ u
  · let c : G ≃+ ZMod (2^u) × ZMod 2 × J :=
      ((a.trans AddEquiv.prodAssoc.symm).trans
        (AddEquiv.prodComm.prodCongr (AddEquiv.refl J))).trans AddEquiv.prodAssoc
    exact block_two_factor hu' c hl
  have : u = 1 := by omega
  subst u
  rw [pow_one] at f
  exact block_klein_factor ((e.trans ((AddEquiv.refl _).prodCongr f)).trans
    AddEquiv.prodAssoc.symm) (by omega)

theorem block_binary_growth (G : Type*) [Fintype G] [DecidableEq G] [AddCommGroup G]
    (hd : 4 ∣ Fintype.card G) (hl : 13*Fintype.card G ≤ 16*R)
    (hR : R < Fintype.card G) (hM : 0 < M) (r : ℕ) : SpacingGrowth G 2 R M r :=
  fixed_lift_growth (by decide) (by omega) hR hM (block_binary_lift G hd hl)

/-- Every denominator class, with no assumption on its common factors. -/
theorem block_prime_growth (G : Type*) [Fintype G] [DecidableEq G] [AddCommGroup G]
    (hp : p.Prime) (hd : p ∣ Fintype.card G) (ht : p = 2 → 4 ∣ Fintype.card G)
    (hl : 6*Fintype.card G ≤ 7*R) (hR : R < Fintype.card G)
    (hM : 0 < M) (r : ℕ) : SpacingGrowth G p R M r := by
  by_cases hp2 : p = 2
  · subst p
    exact block_binary_growth G (ht rfl) (by omega) hR hM r
  have := hp.two_le
  exact fixed_lift_growth hp.two_le (by omega) hR hM (block_odd_lift G hp (by omega) hd hl)

end TongWorld.ArithmeticCuts
