import TongWorld.LowMasks
import TongWorld.SeventeenFactors211
import TongWorld.SeventeenFactors312
import TongWorld.SeventeenFactors615
import TongWorld.SeventeenFactors716

/-! # Selecting the masks for order seventeen -/

set_option Elab.async false
namespace TongWorld.ArithmeticCuts.TriCut.Seventeen

set_option maxHeartbeats 9000000
set_option maxRecDepth 7000

theorem select_two : MaskArray.Covers 17 2 8 Q211.labels := by
  decide +kernel

theorem select_three : MaskArray.Covers 17 3 8 Q312.labels := by
  decide +kernel

theorem select_six : MaskArray.Covers 17 6 8 Q615.labels := by
  decide +kernel

theorem select_seven : MaskArray.Covers 17 7 8 Q716.labels := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Seventeen
