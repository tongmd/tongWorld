import TongWorld.SeventeenCover414
import TongWorld.SeventeenExtra414
import TongWorld.SeventeenDispatch
import TongWorld.FastFiveBoth
import TongWorld.FastFiveBank414
import TongWorld.FastMixedBank414
import TongWorld.MixedCertify
import TongWorld.LowMasks

/-! # Completing the paired tests with four pivots in each mode -/

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q414
open HexCert

def bank : List Label :=
  both FiveBank414.records ++ both MixedBank414.records ++ exceptional

set_option maxHeartbeats 100000000
set_option maxRecDepth 60000

theorem bank_coverage : RowsCover labels bank := by
  have he : table.entries = bank := by decide +kernel
  rw [← he]
  exact coverage

private theorem high_eq : eligible = bank.filter Quick.upper := by
  decide +kernel

theorem choose_four : MaskArray.Covers 17 4 9 labels := by
  decide +kernel

theorem checked_fourteen (K : Type*) [Field K] : Checks bank K := by
  refine ⟨?_,?_,Quick.high_filter high_eq high_coverage,Quick.high_filter high_eq slim_coverage⟩
  · intro m hm
    rcases List.mem_append.mp hm with hm|hm
    · intro A B h hu
      rcases List.mem_append.mp hm with ho|hx
      · have ht := chain_detect h (Packed.certified32_both FiveBank414.checked ho) hu
        exact .inl (.inl ht.poly)
      · exact .inl (.inr (mixed_detect h (Mixed.certified32_both MixedBank414.checked hx) hu))
    exact handle_exceptional K hm
  intro A hl ha hb hc
  have pick := fun {T : Table 17 K} (hr : (flat T).rank ≤ 13) =>
    MaskArray.select choose_four (by decide) hr
  exact row_dispatch bank_coverage (pick ha hl.1) (pick hb hl.2.1) (pick hc hl.2.2)

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q414

namespace TongWorld.ArithmeticCuts
open TriCut Seventeen

/-- The test is symmetric. It applies at ranks twelve and thirteen
with the same exponent on the error. -/
theorem seventeen_thirteen_lower {R : ℕ} (hr : R ≤ 13) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 17 ∣ m → ¬ 17 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 17 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^14 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine mixed_lower (pow_one 17).symm (by decide) hr ?_
  intro A B h ha hb ha' hb' ha'' hb''
  exact detect_fourteen (Q414.checked_fourteen _) h ⟨ha,ha',ha''⟩ ⟨hb,hb',hb''⟩

end TongWorld.ArithmeticCuts
