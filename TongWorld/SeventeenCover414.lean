import TongWorld.SeventeenLinks414

/-! # Coverage for the 4-pivot test at minor size 28 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q414
open Quick Quick.Grouped

private theorem check0 : Checked batches [1, 2, 4, 8, 48, 80, 144, 272, 416, 528, 544, 960, 1040, 1184, 1216, 1312, 1344, 1600, 1792, 2208, 2336, 2368, 2624, 2816] := by
  unfold Checked
  decide +kernel

private theorem check24 : Checked batches [3136, 3200, 3328, 4192, 4288, 4416, 4480, 5152, 5184, 5248, 5376, 5632, 6176, 6208, 6272, 6400, 6656, 8208, 8224, 8384, 8512, 8832, 9280, 9344] := by
  unfold Checked
  decide +kernel

private theorem check48 : Checked batches [9472, 9728, 10304, 10368, 10752, 12416, 12800, 16400, 16416, 16704, 16960, 17280, 17536, 17664, 17920, 18496, 18560, 20544, 20992, 24640, 24704, 25088, 26880, 28928] := by
  unfold Checked
  decide +kernel

private theorem check72 : Checked batches [32784, 32864, 32928, 33056, 33216, 33472, 33600, 33664, 33824, 33856, 34176, 34432, 34880, 34944, 35328, 36928, 36992, 37376, 41024, 41088, 41728, 43264, 45312, 49216] := by
  unfold Checked
  decide +kernel

private theorem check96 : Checked batches [49536, 49792, 49920, 51456, 53504, 57600, 65632, 65984, 66240, 66368, 66432, 66944, 67200, 67776, 67968, 68224, 68640, 69120, 69664, 70208, 70272, 70400, 71696, 74112] := by
  unfold Checked
  decide +kernel

private theorem check120 : Checked batches [74304, 74496, 76032, 77888, 78080, 82112, 82304, 82560, 82688, 83008, 84224, 84480, 86144, 86272, 90368, 98336, 98496, 98624, 98688, 98880, 98944, 99072, 99456, 99584] := by
  unfold Checked
  decide +kernel

private theorem check144 : Checked batches [99840, 100608, 102656, 106752, 107008, 114816, 114944, 115200] := by
  unfold Checked
  decide +kernel

theorem coverage : RowsCover labels table.entries := by
  apply covers linked
  exact finish_check (merge (merge check0 (merge check24 check48)) (merge (merge check72 check96) (merge check120 check144))) (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q414
