import TongWorld.ResiduePower
import TongWorld.ResidueFull
import TongWorld.WindowExamples

/-! # Concrete classes at a mixed modulus and a prime correction -/

namespace TongWorld.ArithmeticCuts

/-- Both local degree choices at order thirteen survive every class. -/
theorem residue_thirteen {M : ℕ} (hM : 0 < M) (r : ℕ) :
    ClassGrowth 13 15 6 M r 8 := by
  have he := (cycle_growth_iff (by decide) (by decide) (by decide)).mp thirteen_mixed.1
  rw [← he]
  exact residue_free_growth (by decide) (by decide) (by decide) hM
    (by rw [show Nat.gcd 13 15 = 1 by decide]; exact Nat.coprime_one_left _) r

/-- The prime-to-three factor is five, so the entire range 40 through
44 admits all classes, including denominators one modulo nine. -/
theorem residue_forty_five {R M : ℕ} (hr : 40 ≤ R) (hR : R < 45) (hM : 0 < M) (r : ℕ) :
    ClassGrowth 45 3 R M r R :=
  residue_high_growth (t:=2) (v:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) hR hr hM r

end TongWorld.ArithmeticCuts
