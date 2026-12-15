import TongWorld.KoszulClasses
import TongWorld.BlockRegimes

/-! # Rank two for record laws and small cycles -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {p n m t M r : ℕ}

/-- Unrestricted optimal denominators eventually carry p even when
the unrestricted cover degree is n-1. -/
theorem koszul_forced [NeZero n] (hp : p.Prime) (hn : n=p^t) (hn' : 4 ≤ n)
    (hm : 2 ≤ m) (hd : p ∣ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) m 2 1 0 ε :=
  block_force_of_gap hp hm (by decide) (fun _ hj => koszul_gap hp hn hn' hm hd hp.pos dvd_rfl hj)

theorem record_koszul_growth {I : Type*} [Fintype I] [DecidableEq I]
    {H : Type*} [Group H] [MulAction H I] (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
    (hI : Fintype.card I = p) (hp : p.Prime) (hn : 4 ≤ p)
    (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    let U := multiMinimum D m 2 M r
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (U ε:ℝ)^2 * ε^p ∧ (U ε:ℝ)^2 * ε^p ≤ B) ∧
    Tendsto (fun ε : ℝ => Real.log (U ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 ((p:ℝ)/2)) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [record_prime_minimum o D ht hD hI hp]
  simpa only [Nat.cast_ofNat] using koszul_growth hp (pow_one p).symm hn hm hd hM hL hu

/-- At four labels odd denominators cost an entire extra power. -/
theorem koszul_four :
    ClassGrowth 4 2 2 2 0 2 ∧ ClassGrowth 4 2 2 2 1 4 ∧ ClassGrowth 4 8 2 16 3 4 := by
  have h := koszul_prime_classes Nat.prime_two (by decide : 4 = 2^2) (by decide)
  exact ⟨h 0,h 1,koszul_growth Nat.prime_two (by decide : 4 = 2^2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- At order three rank two is already in the all-class range. -/
theorem koszul_three (hM : 0 < M) (r : ℕ) : SpacingGrowth (ZMod 3) 3 2 M r :=
  block_power_growth (by decide) (by decide : 0 < 1) (by decide) (by decide)
    (by decide) hM r

end TongWorld.ArithmeticCuts
