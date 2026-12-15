import TongWorld.CleanUpper

/-! # A bounded test for approximations supported on the target labels -/

namespace TongWorld.ArithmeticCuts

/-- Count the visible numerators separately at each prime power in md.
The same coefficients are used at every prime power. -/
def CapacityTest (I : Type*) [Fintype I] (R m d : ℕ) (ε : ℝ) : Prop :=
  ∃ c : I → ℕ, (∀ i, c i ≤ 2*d) ∧
    (∀ b : ℕ, IsPrimePow b → b ∣ m*d →
      (Finset.univ.filter fun i => ¬ b ∣ c i).card ≤ R) ∧
    (∑ i, ((d:ℝ)-c i)^2) ≤ (d:ℝ)^2*(ε^2*Fintype.card I)

end TongWorld.ArithmeticCuts
