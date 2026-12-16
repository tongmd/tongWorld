import TongWorld.NineteenBank415
import TongWorld.NineteenBank516

/-! # The last two intermediate ranks share numerator sixteen -/

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen
open HexCert

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 90000 in
theorem nineteen_critical_sizes :
    [[Q415.Low.labels.length,Q415.early.length,Q415.late.length,Q415.slim.length,
      NineteenFive415.records.length,NineteenMixed415.records.length,Q415.exceptional.length],
     [Q516.Low.labels.length,Q516.early.length,Q516.late.length,Q516.slim.length,
      NineteenFive516.records.length,NineteenMixed516.records.length,Q516.exceptional.length]] =
    [[162,140,70,55,1309,1640,66],[221,196,56,66,970,2487,125]] := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Nineteen

namespace TongWorld.ArithmeticCuts
open TriCut Nineteen

theorem nineteen_fourteen_lower {R : ℕ} (hr : R ≤ 14) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 19 ∣ m → ¬ 19 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 19 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^16 := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  refine mixed_lower (pow_one 19).symm (by decide) hr ?_
  intro A B h ha hb ha' hb' ha'' hb''
  have x := Q516.checked_five (ZMod 19)
  have y := Q415.checked_four (ZMod 19)
  exact detect_sixteen (covered_side x y (by decide)) (covered_side y x (by decide))
    h ⟨ha,ha',ha''⟩ ⟨hb,hb',hb''⟩

end TongWorld.ArithmeticCuts
