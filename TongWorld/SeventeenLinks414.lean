import TongWorld.SeventeenIndex414
import TongWorld.SeventeenGroups414

/-! # Group indices for the 4-pivot test at minor size 28 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q414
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

theorem linked : batches.all (source table) = true := by
  simp only [batches,List.all_append,link0,link1,link2,link3,link4,Bool.and_self]

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q414
