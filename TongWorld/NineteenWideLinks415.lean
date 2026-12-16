import TongWorld.NineteenIndex415
import TongWorld.NineteenWideGroups415

/-! # Verifying references for the wide cases -/

set_option Elab.async false
set_option maxRecDepth 160000
set_option maxHeartbeats 190000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q415.Wide
open Quick Quick.Grouped

private theorem link0 : part0.all (source table) = true := by
  decide +kernel

theorem linked : batches.all (source table) = true := by
  simp only [batches,List.all_append,link0,Bool.and_self]

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q415.Wide
