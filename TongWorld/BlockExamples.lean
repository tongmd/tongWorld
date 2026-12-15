import TongWorld.BlockRecords
import TongWorld.BlockFifths
import TongWorld.BlockUpper

/-! # Two transitions in the denominator problem -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

/-- On eight labels the two ranges are adjacent. At rank five,
odd denominators pay at least the sixth power of the tolerance. -/
theorem block_eight {M r : ℕ} (hM : 0 < M) (hPM : 2 ∣ M) (hu : ¬ 2 ∣ r) :
    let D := multiMinimum (fun i j : ZMod 8 => i+j) 2
    CycleGrowth 8 2 5 5 5 ∧
    (∀ ε : ℝ, 0 < ε → 1/(8:ℝ)^6 ≤ (D 5 M r ε:ℝ)^5 * ε^6) ∧
    Tendsto (fun ε : ℝ => (D 5 M r ε:ℝ)/(D 5 1 0 ε:ℝ)) (𝓝[>] 0) atTop ∧
    (∀ᶠ ε : ℝ in 𝓝[>] 0, 2 ∣ D 5 1 0 ε) ∧
    (∀ s : ℕ, SpacingGrowth (ZMod 8) 2 6 M s) := by
  have hn : 8 = 2^3 := rfl
  refine ⟨block_baseline Nat.prime_two hn (by decide) (by decide),?_,
    block_prime_gap Nat.prime_two hn hM hPM hu (by decide) (by decide),
    block_prime_forced Nat.prime_two hn (by decide) (by decide),
    block_power_growth Nat.prime_two (by decide) hn (by decide) (by decide) hM⟩
  intro ε he
  simpa only [show unitLevel 8 5 = 6 by decide, Nat.cast_ofNat] using
    block_class_bound (R := 5) Nat.prime_two hn dvd_rfl (by decide) hM hPM hu
      (by decide) (by decide) he

/-- At order 25 the high-rank assertion applies to both group laws. -/
theorem block_twenty_five (G : Type*) [Fintype G] [DecidableEq G] [AddCommGroup G]
    (hn : Fintype.card G = 25) {R M : ℕ} (hr : 20 ≤ R) (hR : R < 25)
    (hM : 0 < M) (r : ℕ) : SpacingGrowth G 5 R M r :=
  block_five_growth G (by rw [hn]; decide) (by omega) (by omega) hM r

end TongWorld.ArithmeticCuts
