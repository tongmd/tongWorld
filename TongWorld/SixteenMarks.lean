import TongWorld.LowMasks
import TongWorld.SixteenFactors210
import TongWorld.SixteenFactors312
import TongWorld.SixteenFactors413
import TongWorld.SixteenFactors514
import TongWorld.SixteenFactors715

/-! # Choosing a label from each low kernel in order sixteen -/

set_option Elab.async false
namespace TongWorld.ArithmeticCuts.TriCut.Sixteen

set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem two_marks : MaskArray.Covers 16 2 7 Q210.labels := by
  decide +kernel

theorem three_marks : MaskArray.Covers 16 3 8 Q312.labels := by
  decide +kernel

theorem four_marks : MaskArray.Covers 16 4 8 Q413.labels := by
  decide +kernel

theorem five_marks : MaskArray.Covers 16 5 8 Q514.labels := by
  decide +kernel

theorem seven_marks : MaskArray.Covers 16 7 7 Q715.labels := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Sixteen
