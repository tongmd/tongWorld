import TongWorld.EvenGrowth
import TongWorld.EvenLabels
import TongWorld.FastHex
import TongWorld.SixteenMarks
import TongWorld.SixteenBank210
import TongWorld.SixteenBank312
import TongWorld.SixteenBank413
import TongWorld.SixteenBank514
import TongWorld.SixteenBank715
import TongWorld.SixteenHigh312
import TongWorld.SixteenHigh413
import TongWorld.SixteenHigh514

/-! # Koszul minor tests for the four intermediate ranks at order sixteen -/

namespace TongWorld.ArithmeticCuts.TriCut.Sixteen
open HexCert

theorem two_low (K : Type*) [Field K] : LowDetect 7 14 10 K 16 :=
  low_detect_of_bank Q210.bank_coverage (certified (Packed.valid Bank210.checked))
    (MaskArray.select two_marks (by decide))

theorem three_low (K : Type*) [Field K] : LowDetect 8 13 12 K 16 :=
  low_detect_of_bank Q312.bank_coverage (certified (Packed.valid Bank312.checked))
    (MaskArray.select three_marks (by decide))

theorem four_low (K : Type*) [Field K] : LowDetect 8 12 13 K 16 :=
  low_detect_of_bank Q413.bank_coverage (certified (Packed.valid Bank413.checked))
    (MaskArray.select four_marks (by decide))

theorem five_low (K : Type*) [Field K] : LowDetect 8 11 14 K 16 :=
  low_detect_of_bank Q514.bank_coverage (certified (Packed.valid Bank514.checked))
    (MaskArray.select five_marks (by decide))

theorem seven_low (K : Type*) [Field K] : LowDetect 7 9 15 K 16 :=
  low_detect_of_bank Q715.bank_coverage (certified (Packed.valid Bank715.checked))
    (MaskArray.select seven_marks (by decide))

theorem three_high (K : Type*) [Field K] : HighDetect 8 13 12 K 16 :=
  high_detect_of_bank Q312.high₁ Q312.high₂ Q312.high₃ Q312.high₄
    (certified (Packed.valid Bank312.checked)) Q312.pick

theorem four_high (K : Type*) [Field K] : HighDetect 8 12 13 K 16 :=
  high_detect_of_bank Q413.high₁ Q413.high₂ Q413.high₃ Q413.high₄
    (certified (Packed.valid Bank413.checked)) Q413.pick

theorem five_high (K : Type*) [Field K] : HighDetect 8 11 14 K 16 :=
  high_detect_of_bank Q514.high₁ Q514.high₂ Q514.high₃ Q514.high₄
    (certified (Packed.valid Bank514.checked)) Q514.pick

end TongWorld.ArithmeticCuts.TriCut.Sixteen

namespace TongWorld.ArithmeticCuts
open TriCut.Sixteen
variable {R : ℕ}

theorem sixteen_nine_lower (h : R ≤ 9) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 2 ∣ m → ¬ 2 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 16 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^15 :=
  even_strict_lower (by decide : 16 = 2^4) (by decide : 16 = 2*8)
    (by decide) (by decide) (by decide) h (seven_low _) (two_low _)

theorem sixteen_eleven_lower (h : R ≤ 11) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 2 ∣ m → ¬ 2 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 16 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^14 :=
  even_lower (by decide : 16 = 2^4) (by decide : 16 = 2*8)
    (by decide) (by decide) (by decide) h (five_low _) (three_low _)
    (five_high _) (three_high _)

theorem sixteen_twelve_lower (h : R ≤ 12) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 2 ∣ m → ¬ 2 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 16 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^13 :=
  even_lower (by decide : 16 = 2^4) (by decide : 16 = 2*8)
    (by decide) (by decide) (by decide) h (four_low _) (four_low _)
    (four_high _) (four_high _)

end TongWorld.ArithmeticCuts
