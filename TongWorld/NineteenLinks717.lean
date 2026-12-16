import TongWorld.NineteenIndex717
import TongWorld.NineteenGroups717

/-! # Group indices for the 7-pivot test at minor size 34 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q717
open Quick Quick.Grouped

theorem linked : batches.all (source table) = true := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q717
