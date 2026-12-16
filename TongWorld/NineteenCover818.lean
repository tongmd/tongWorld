import TongWorld.NineteenLinks818

/-! # Coverage for the 8-pivot test at minor size 36 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q818
open Quick Quick.Grouped

private theorem check0 : Checked batches [1, 2, 12, 20, 56, 88, 100, 104, 164, 240] := by
  unfold Checked
  decide +kernel

private theorem check10 : Checked batches [368, 424, 432, 452, 456, 464, 708, 712, 840, 1504] := by
  unfold Checked
  decide +kernel

private theorem check20 : Checked batches [1576, 1744, 1872, 1888, 1952, 2712, 2820, 2896, 5680, 6080] := by
  unfold Checked
  decide +kernel

private theorem check30 : Checked batches [6704, 7056, 7104, 7840, 8928, 11312, 11336, 12048, 12160, 13316] := by
  unfold Checked
  decide +kernel

private theorem check40 : Checked batches [14088, 15136, 15456, 15744, 15936, 16000, 16792, 22752, 24320, 28288] := by
  unfold Checked
  decide +kernel

private theorem check50 : Checked batches [30224, 31232, 31744, 34704, 35864, 39520, 39944, 45064, 47296, 48384] := by
  unfold Checked
  decide +kernel

private theorem check60 : Checked batches [49156, 49184, 49296, 50048, 53520, 53568, 55360, 58880, 59648, 65544] := by
  unfold Checked
  decide +kernel

private theorem check70 : Checked batches [66016, 66564, 71552, 75856, 77828, 81952, 82112, 82320, 89104, 90176] := by
  unfold Checked
  decide +kernel

private theorem check80 : Checked batches [98320, 98336, 99008, 104512, 106560, 110720, 117760, 131076, 131080, 131984] := by
  unfold Checked
  decide +kernel

private theorem check90 : Checked batches [134976, 139616, 145488, 147488, 147648, 153616, 155712, 156032, 163856, 163872] := by
  unfold Checked
  decide +kernel

private theorem check100 : Checked batches [165760, 168128, 172224, 176896, 184448, 196624, 198176, 199200, 201408, 201536] := by
  unfold Checked
  decide +kernel

private theorem check110 : Checked batches [203072, 203904, 205184, 208000, 208128, 209024, 213056, 213376, 217344, 221952] := by
  unfold Checked
  decide +kernel

private theorem check120 : Checked batches [232192, 232576, 234112, 235008, 237696, 262148, 262184, 262352, 262536, 262624] := by
  unfold Checked
  decide +kernel

private theorem check130 : Checked batches [263696, 264976, 265232, 265664, 265920, 266048, 269184, 269600, 271296, 273952] := by
  unfold Checked
  decide +kernel

private theorem check140 : Checked batches [275552, 276000, 282632, 283232, 288800, 290304, 290944, 291072, 294928, 299168] := by
  unfold Checked
  decide +kernel

private theorem check150 : Checked batches [303168, 303488, 306688, 311360, 311936, 313088, 314496, 327696, 327776, 331648] := by
  unfold Checked
  decide +kernel

private theorem check160 : Checked batches [335904, 335936, 342272, 344128, 348288, 352384, 365824, 367104, 393440, 393632] := by
  unfold Checked
  decide +kernel

private theorem check170 : Checked batches [394176, 394688, 395072, 399904, 401424, 407040, 407616, 407680, 412544, 413760] := by
  unfold Checked
  decide +kernel

private theorem check180 : Checked batches [413824, 432384, 432640, 435456, 438784, 465920, 477696, 493632] := by
  unfold Checked
  decide +kernel

theorem coverage : RowsCover labels table.entries := by
  apply covers linked
  exact finish_check (merge (merge (merge (merge check0 check10) (merge check20 check30)) (merge (merge check40 check50) (merge check60 (merge check70 check80)))) (merge (merge (merge check90 check100) (merge check110 (merge check120 check130))) (merge (merge check140 check150) (merge check160 (merge check170 check180))))) (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q818
