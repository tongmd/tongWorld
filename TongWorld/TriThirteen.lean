import TongWorld.ThirteenMarks
import TongWorld.OddGrowth
import TongWorld.KoszulGrowth
import TongWorld.SeedPrime
import TongWorld.HighUpper

/-! # Ranks seven through nine at order thirteen -/

namespace TongWorld.ArithmeticCuts
open TriCut

variable {R L : ℕ}

local instance thirteenPrime : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem thirteen_eight_lower (hR : R ≤ 8) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 13 ∣ m → ¬ 13 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 13 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^12 :=
  odd_lower (pow_one 13).symm (by decide : 13 = 2*6+1) (by decide)
    (by decide) (by decide) hR (ThirteenQuints.quints_low_detect _) (ThirteenPairs.pairs_low_detect _)

theorem thirteen_nine_lower (hR : R ≤ 9) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 13 ∣ m → ¬ 13 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 13 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^11 :=
  odd_lower (pow_one 13).symm (by decide : 13 = 2*6+1) (by decide)
    (by decide) (by decide) hR (ThirteenQuads.quads_low_detect _) (ThirteenTriples.triples_low_detect _)

theorem thirteen_middle_classes (hr : 7 ≤ R) (hR : R ≤ 9) (hL : 0 < L) (a : ℕ) :
    ClassGrowth 13 13 R L a (if 13 ∣ L ∧ ¬ 13 ∣ a then (if R=9 then 11 else 12) else R) := by
  have hp := (by decide : Nat.Prime 13)
  have hn : 13 = 13^1 := (pow_one 13).symm
  split_ifs with h ht
  · obtain ⟨C,hC,hc⟩ := thirteen_nine_lower hR
    exact koszul_class_of_bounds hp.two_le dvd_rfl hL h.1 h.2 (by omega)
      ⟨C,hC,hc⟩ (high_upper hp hn (by omega) (by omega) (by decide) (by omega) hL a)
  · obtain ⟨C,hC,hc⟩ := thirteen_eight_lower (by omega : R ≤ 8)
    exact koszul_class_of_bounds hp.two_le dvd_rfl hL h.1 h.2 (by omega)
      ⟨C,hC,hc⟩ (high_upper hp hn (by omega) (by omega) (by decide) (by omega) hL a)
  · have hmax : max R (13-R) = R := by omega
    simpa only [hmax] using seed_char_growth hp hn (by omega : 0 < R) (by omega) hL h

end TongWorld.ArithmeticCuts
