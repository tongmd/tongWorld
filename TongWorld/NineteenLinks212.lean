import TongWorld.NineteenIndex212
import TongWorld.NineteenGroups212

/-! # Group indices for the 2-pivot test at minor size 24 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q212
open Quick Quick.Grouped

theorem linked : batches.all (source table) = true := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q212
