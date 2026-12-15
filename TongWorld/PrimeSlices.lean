import TongWorld.PrimeSquareCut
import TongWorld.PrimeCut
import TongWorld.FlatCut
import TongWorld.RadialLift

/-! # The first n−1 slices of an addition tensor of prime order -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {n m R d r : ℕ} {ε : ℝ}

/-- Either a ramified square or a characteristic with no short return
gives a common obstruction on the first n−1 slices. -/
def primeObstruction (n m R : ℕ) : Prop :=
  n^2 ∣ m ∨ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ n ∧
    ∀ j : ℕ, 0 < j → j ≤ R → ¬ p^j ≡ 1 [MOD n]

theorem prime_slice_bound [NeZero n] (hn : n.Prime) (hm : 2 ≤ m)
    (hR : R < n-1) (ho : primeObstruction n m R)
    (hf : MultiFeasible (fun i j : ZMod n => i+j) m R d ε) :
    1 ≤ (d:ℝ)^R * ((n:ℝ) * |ε|)^(n-1) := by
  have h : 1 ≤ (d:ℝ)^R * ((Fintype.card (ZMod n):ℝ) * |ε|)^Fintype.card (Fin (n-1)) := by
    rcases ho with h|⟨p,hp,hpm,hne,h⟩
    · exact flat_pair_lower (primeEmb hn) (primeEmb hn) hn h
        (by rw [Fintype.card_fin]; exact hR) (prime_square_cut hn) hf
    · letI : Fact p.Prime := ⟨hp⟩
      exact flat_cut_lower (primeEmb hn) hp hpm hm (prime_cut hn hne h) hf
  simpa only [ZMod.card,Fintype.card_fin] using h

theorem prime_slice_lower [NeZero n] (hn : n.Prime) (hm : 2 ≤ m)
    (hr : 0 < R) (hR : R < n-1) (ho : primeObstruction n m R) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε:ℝ)^R * ε^(n-1) := by
  have hn' := hn.pos
  refine ⟨1/(n:ℝ)^(n-1),by positivity,fun ε he _ => ?_⟩
  have h := prime_slice_bound hn hm hR ho (multi_minimum_spec (ZMod n) hr hm Nat.one_pos 0 he).1
  rw [abs_of_pos he,mul_pow] at h
  rw [div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

/-- Uniform power bounds and the resulting limit on a cyclic table. -/
def CycleGrowth (n m R p q : ℕ) [NeZero n] : Prop :=
  let D := fun ε => multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε
  (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    A ≤ (D ε:ℝ)^q * ε^p ∧ (D ε:ℝ)^q * ε^p ≤ B) ∧
  Tendsto (fun ε : ℝ => Real.log (D ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 ((p:ℝ)/q))

theorem cycle_growth_bounds [NeZero n] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hl : ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε:ℝ)^q * ε^p)
    (hu : ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ d : ℕ, d ≤ C*t^p ∧ MultiFeasible (fun i j : ZMod n => i+j) m R d (B/(t:ℝ)^q)) :
    CycleGrowth n m R p q :=
  ⟨multi_growth_bounds hp hq hl hu,multi_growth_limit hp hq hl hu⟩

/-- For an odd prime n=2r+1≥5, two products cost exponent r
when n² divides m or m has a prime divisor of order greater than two. -/
theorem radial_exponent (hn : (2*r+1).Prime) (hr : 2 ≤ r) (hm : 2 ≤ m)
    (ho : primeObstruction (2*r+1) m 2) : CycleGrowth (2*r+1) m 2 r 1 := by
  refine cycle_growth_bounds (by omega) Nat.one_pos ?_ (radial_upper (by omega) hm)
  let n := 2*r+1
  have hn' : 0 < n := hn.pos
  refine ⟨1/(n:ℝ)^r,by positivity,fun ε he _ => ?_⟩
  let D := multiMinimum (fun i j : ZMod (2*r+1) => i+j) m 2 1 0 ε
  have h : 1 ≤ (D:ℝ)^2 * ((n:ℝ) * |ε|)^(2*r+1-1) :=
    prime_slice_bound hn hm (by omega) ho
      (multi_minimum_spec (ZMod (2*r+1)) (by decide : 0 < 2) hm Nat.one_pos 0 he).1
  rw [Nat.add_sub_cancel,Nat.mul_comm 2 r,abs_of_pos he,pow_mul,← mul_pow] at h
  have h' : 1 ≤ (D:ℝ) * ((n:ℝ)*ε)^r := by
    have hx : 0 ≤ (D:ℝ)*((n:ℝ)*ε)^r := by positivity
    nlinarith only [hx,h]
  rw [div_le_iff₀ (by positivity),pow_one]
  rw [mul_pow] at h'
  exact h'.trans_eq (by unfold D; ring)

end TongWorld.ArithmeticCuts
