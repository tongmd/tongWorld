import TongWorld.OddMixed
import TongWorld.SeventeenMarks
import TongWorld.SeventeenBank211
import TongWorld.SeventeenBank312
import TongWorld.SeventeenBank615
import TongWorld.SeventeenBank716

/-! # Paired Koszul tests at order seventeen -/

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen
open HexCert

theorem low_two_pivots (K : Type*) [Field K] : LowEither 8 15 11 K 17 :=
  combined_low Q211.bank_coverage FiveBank211.checked MixedBank211.checked select_two (by decide)

theorem low_three_pivots (K : Type*) [Field K] : LowEither 8 14 12 K 17 :=
  combined_low Q312.bank_coverage FiveBank312.checked MixedBank312.checked select_three (by decide)

theorem low_six_pivots (K : Type*) [Field K] : LowEither 8 11 15 K 17 :=
  combined_low Q615.bank_coverage FiveBank615.checked MixedBank615.checked select_six (by decide)

theorem low_seven_pivots (K : Type*) [Field K] : LowEither 8 10 16 K 17 :=
  combined_low Q716.bank_coverage FiveBank716.checked MixedBank716.checked select_seven (by decide)

end TongWorld.ArithmeticCuts.TriCut.Seventeen

namespace TongWorld.ArithmeticCuts
open TriCut.Seventeen
variable {R : ℕ}

theorem seventeen_ten_lower (h : R ≤ 10) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 17 ∣ m → ¬ 17 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 17 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^16 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact TriCut.odd_mixed_lower (pow_one 17).symm (by decide : 17 = 2*8+1)
    (by decide) (by decide) h (low_seven_pivots _) (low_two_pivots _)

theorem seventeen_eleven_lower (h : R ≤ 11) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 17 ∣ m → ¬ 17 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 17 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^15 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact TriCut.odd_mixed_lower (pow_one 17).symm (by decide : 17 = 2*8+1)
    (by decide) (by decide) h (low_six_pivots _) (low_three_pivots _)

end TongWorld.ArithmeticCuts
