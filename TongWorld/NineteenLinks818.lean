import TongWorld.NineteenIndex818
import TongWorld.NineteenGroups818

/-! # Group indices for the 8-pivot test at minor size 36 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q818
open Quick Quick.Grouped

theorem linked : batches.all (source table) = true := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q818
