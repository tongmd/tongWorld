import TongWorld.NineteenIndex313
import TongWorld.NineteenGroups313

/-! # Group indices for the 3-pivot test at minor size 26 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q313
open Quick Quick.Grouped

theorem linked : batches.all (source table) = true := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q313
