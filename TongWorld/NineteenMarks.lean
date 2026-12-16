import TongWorld.LowMasks
import TongWorld.NineteenFactors212
import TongWorld.NineteenFactors313
import TongWorld.NineteenFactors717
import TongWorld.NineteenFactors818

/-! # Pivot selection for three pairs of minors at order nineteen -/

set_option Elab.async false
namespace TongWorld.ArithmeticCuts.TriCut.Nineteen

set_option maxHeartbeats 50000000
set_option maxRecDepth 14000

theorem select_two : MaskArray.Covers 19 2 9 Q212.labels := by
  decide +kernel

theorem select_three : MaskArray.Covers 19 3 9 Q313.labels := by
  decide +kernel

theorem select_seven : MaskArray.Covers 19 7 9 Q717.labels := by
  decide +kernel

theorem select_eight : MaskArray.Covers 19 8 9 Q818.labels := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Nineteen
