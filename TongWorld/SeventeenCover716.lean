import TongWorld.SeventeenLinks716

/-! # Coverage for the 7-pivot test at minor size 32 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q716
open Quick Quick.Grouped

private theorem check0 : Checked batches [1, 2, 12, 20, 56, 88, 104, 164, 324, 368, 432, 464, 840, 904, 1416, 1424] := by
  unfold Checked
  decide +kernel

private theorem check16 : Checked batches [1504, 1672, 1760, 3008, 3076, 3616, 3776, 3856, 4832, 5664, 6496, 6544, 6688, 7264, 8400, 8672] := by
  unfold Checked
  decide +kernel

private theorem check32 : Checked batches [11040, 12320, 12368, 12928, 13056, 13504, 14400, 15376, 17584, 17712, 18000, 19152, 20488, 22144, 22592, 22912] := by
  unfold Checked
  decide +kernel

private theorem check48 : Checked batches [24584, 24708, 25232, 25280, 26144, 26688, 27904, 29248, 32772, 32776, 32944, 34240, 34624, 34688, 37920, 38032] := by
  unfold Checked
  decide +kernel

private theorem check64 : Checked batches [38992, 41232, 42016, 43024, 43648, 46336, 49568, 50192, 51296, 51968, 53264, 53568, 54400, 57376, 58112, 65540] := by
  unfold Checked
  decide +kernel

private theorem check80 : Checked batches [65744, 66320, 66400, 66464, 67392, 68992, 71816, 72832, 72960, 73216, 74256, 75520, 75784, 75824, 75840, 77832] := by
  unfold Checked
  decide +kernel

private theorem check96 : Checked batches [81928, 82016, 83984, 86032, 86048, 86208, 91200, 91264, 92288, 94592, 98528, 98960, 99904, 100400, 101440, 102480] := by
  unfold Checked
  decide +kernel

private theorem check112 : Checked batches [103168, 104576, 106944, 108800, 115136, 115744, 117376] := by
  unfold Checked
  decide +kernel

theorem coverage : RowsCover labels table.entries := by
  apply covers linked
  exact finish_check (merge (merge (merge check0 check16) (merge check32 check48)) (merge (merge check64 check80) (merge check96 check112))) (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q716
