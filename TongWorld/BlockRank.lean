import TongWorld.BlockFactor
import TongWorld.BlockPower
import TongWorld.BlockGrowth

/-! # A uniform range of ranks at a prime dividing the group order -/

namespace TongWorld.ArithmeticCuts

/-- Budget of the weighted top coefficient on q labels. -/
def blockRank (q : ℕ) := q - (q+2)/5

theorem block_rank_iff {q R : ℕ} : blockRank q ≤ R ↔ 4*q ≤ 5*R+2 := by
  unfold blockRank
  omega

/-- The largest ratio in this construction for q ≥ 3 occurs at q = 7. -/
theorem block_rank_bounds {q : ℕ} (hq : 3 ≤ q) :
    0 < blockRank q ∧ blockRank q < q ∧ 7*blockRank q ≤ 6*q ∧
      (7*blockRank q = 6*q ↔ q = 7) := by
  unfold blockRank
  omega

variable {G K : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [Fintype K] [AddCommGroup K] {q t p R M r : ℕ}

theorem block_factor_lift (hp : p.Prime) (ht : 0 < t) (he : q = p^t) (hq : 3 ≤ q)
    (e : G ≃+ ZMod q × K) (hl : Fintype.card K * blockRank q ≤ R) :
    FixedLift G p R := by
  classical
  letI : NeZero q := ⟨by omega⟩
  obtain ⟨hr,hR,_⟩ := block_rank_bounds hq
  exact fixed_lift_factor hp.two_le e hl
    (block_power_lift hp ht he hr hR (block_rank_iff.mp le_rfl))

/-- One primary direct factor suffices. The other factor may itself
have p-torsion. Every class has the spacing exponent. -/
theorem block_factor_growth (hp : p.Prime) (ht : 0 < t) (he : q = p^t) (hq : 3 ≤ q)
    (e : G ≃+ ZMod q × K) (hl : Fintype.card K * blockRank q ≤ R)
    (hR : R < Fintype.card G) (hM : 0 < M) (r : ℕ) : SpacingGrowth G p R M r :=
  fixed_lift_growth hp.two_le ((Nat.mul_pos Fintype.card_pos
    (block_rank_bounds hq).1).trans_le hl) hR hM (block_factor_lift hp ht he hq e hl)

theorem block_scaled_lift {a b : ℕ} (hp : p.Prime) (ht : 0 < t) (he : q = p^t)
    (hq : 3 ≤ q) (e : G ≃+ ZMod q × K) (hb : 0 < b)
    (h : b*blockRank q ≤ a*q) (hl : a*Fintype.card G ≤ b*R) : FixedLift G p R := by
  letI : NeZero q := ⟨by omega⟩
  apply block_factor_lift hp ht he hq e
  have hc : Fintype.card G = q * Fintype.card K := by
    rw [Fintype.card_congr e.toEquiv,Fintype.card_prod,ZMod.card]
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    _ = b*blockRank q * Fintype.card K := by ring
    _ ≤ a*q * Fintype.card K := Nat.mul_le_mul_right _ h
    _ = a*Fintype.card G := by rw [hc,mul_assoc]
    _ ≤ _ := hl

theorem block_uniform_lift (hp : p.Prime) (ht : 0 < t) (he : q = p^t) (hq : 3 ≤ q)
    (e : G ≃+ ZMod q × K) (hl : 6*Fintype.card G ≤ 7*R) : FixedLift G p R := by
  exact block_scaled_lift hp ht he hq e (by decide) (block_rank_bounds hq).2.2.1 hl

/-- No coordinates are needed in the hypothesis. At an odd prime dividing
the order, an elementary divisor of size at least three always exists. -/
theorem block_odd_lift (G : Type*) [Fintype G] [DecidableEq G] [AddCommGroup G]
    (hp : p.Prime) (ho : 2 < p) (hd : p ∣ Fintype.card G)
    (hl : 6*Fintype.card G ≤ 7*R) : FixedLift G p R := by
  obtain ⟨t,K,inst,g,ht,⟨e⟩⟩ := block_prime_factor G hp hd
  exact block_uniform_lift hp ht rfl (ho.trans_le (Nat.le_self_pow ht.ne' p)) e hl

end TongWorld.ArithmeticCuts
