import TongWorld.ResidueOdd
import TongWorld.ResidueSpacing
import TongWorld.ResidueObstruction

/-! # At an odd prime, unit classes can attain the spacing bound without a splitting -/

namespace TongWorld.ArithmeticCuts

variable {p M r : ℕ} [NeZero p]

/-- At the last proper rank the cyclic table of odd prime order has
exponent one in every class when the correction modulus is the order. -/
theorem residue_prime_spacing (hp : p.Prime) (ho : 2 < p) (hM : 0 < M) (r : ℕ) :
    ClassGrowth p p (p-1) M r (p-1) :=
  residue_spacing hp.two_le (by omega) (by omega) hM (residue_odd_lift hp ho)

/-- A unit denominator rules out every polynomial splitting with both
degrees below p. This obstruction does not extend to CP grids. -/
theorem residue_separation (hp : p.Prime) (ho : 2 < p) (hu : ¬ p ∣ r) :
    ClassGrowth p p (p-1) p r (p-1) ∧
      ∀ d : ℕ, d ≡ r [MOD p] → ¬ SplitCover p p (p-1) (p-1) d := by
  refine ⟨residue_prime_spacing hp ho hp.pos r,fun d hd =>
    split_cover_obstruction hp dvd_rfl (fun h => hu ?_) (by omega) (by omega)⟩
  exact Nat.dvd_of_mod_eq_zero ((show r % p = d % p from hd.symm).trans (Nat.mod_eq_zero_of_dvd h))

end TongWorld.ArithmeticCuts
