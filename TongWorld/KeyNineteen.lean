import TongWorld.OddMixed
import TongWorld.NineteenMarks
import TongWorld.NineteenBank212
import TongWorld.NineteenBank313
import TongWorld.NineteenBank717
import TongWorld.NineteenBank818

/-! # Paired lower bounds at order nineteen -/

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen
open HexCert

theorem low_two_pivots (K : Type*) [Field K] : LowEither 9 17 12 K 19 :=
  combined_low Q212.bank_coverage NineteenFive212.checked NineteenMixed212.checked
    select_two (by decide)

theorem low_three_pivots (K : Type*) [Field K] : LowEither 9 16 13 K 19 :=
  combined_low Q313.bank_coverage NineteenFive313.checked NineteenMixed313.checked
    select_three (by decide)

theorem low_seven_pivots (K : Type*) [Field K] : LowEither 9 12 17 K 19 :=
  combined_low Q717.bank_coverage NineteenFive717.checked NineteenMixed717.checked
    select_seven (by decide)

theorem low_eight_pivots (K : Type*) [Field K] : LowEither 9 11 18 K 19 :=
  combined_low Q818.bank_coverage NineteenFive818.checked NineteenMixed818.checked
    select_eight (by decide)

end TongWorld.ArithmeticCuts.TriCut.Nineteen

namespace TongWorld.ArithmeticCuts
open TriCut.Nineteen
variable {R : ℕ}

theorem nineteen_eleven_lower (h : R ≤ 11) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 19 ∣ m → ¬ 19 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 19 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^18 := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact TriCut.odd_mixed_lower (pow_one 19).symm (by decide : 19 = 2*9+1)
    (by decide) (by decide) h (low_eight_pivots _) (low_two_pivots _)

theorem nineteen_twelve_lower (h : R ≤ 12) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 19 ∣ m → ¬ 19 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 19 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^17 := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact TriCut.odd_mixed_lower (pow_one 19).symm (by decide : 19 = 2*9+1)
    (by decide) (by decide) h (low_seven_pivots _) (low_three_pivots _)

end TongWorld.ArithmeticCuts
