import TongWorld.NineteenIndex516
import TongWorld.NineteenLowGroups516

/-! # Verifying references for the low cases -/

set_option Elab.async false
set_option maxRecDepth 160000
set_option maxHeartbeats 190000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q516.Low
open Quick Quick.Grouped

private theorem link0 : part0.all (source table) = true := by
  decide +kernel

private theorem link1 : part1.all (source table) = true := by
  decide +kernel

private theorem link2 : part2.all (source table) = true := by
  decide +kernel

private theorem link3 : part3.all (source table) = true := by
  decide +kernel

private theorem link4 : part4.all (source table) = true := by
  decide +kernel

private theorem link5 : part5.all (source table) = true := by
  decide +kernel

theorem linked : batches.all (source table) = true := by
  simp only [batches,List.all_append,link0,link1,link2,link3,link4,link5,Bool.and_self]

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q516.Low
