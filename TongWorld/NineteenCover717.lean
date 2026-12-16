import TongWorld.NineteenLinks717

/-! # Coverage for the 7-pivot test at minor size 34 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q717
open Quick Quick.Grouped

private theorem check0 : Checked batches [1, 2, 4, 112, 208, 304, 776, 1032, 1552, 1696] := by
  unfold Checked
  decide +kernel

private theorem check10 : Checked batches [1824, 2312, 2464, 2496, 2576, 3088, 3168, 4616, 4704, 5824] := by
  unfold Checked
  decide +kernel

private theorem check20 : Checked batches [8544, 10112, 10248, 12560, 15360, 16408, 16608, 20224, 22560, 26752] := by
  unfold Checked
  decide +kernel

private theorem check30 : Checked batches [28800, 29184, 32928, 37952, 39296, 40976, 43520, 45184, 49216, 53376] := by
  unfold Checked
  decide +kernel

private theorem check40 : Checked batches [57600, 65696, 69376, 73792, 74784, 75520, 76032, 81952, 81984, 86144] := by
  unfold Checked
  decide +kernel

private theorem check50 : Checked batches [86272, 90240, 98336, 98368, 102528, 114816, 116224, 131080, 131088, 134912] := by
  unfold Checked
  decide +kernel

private theorem check60 : Checked batches [136384, 139328, 139552, 142848, 143488, 147520, 151808, 153088, 163872, 163904] := by
  unfold Checked
  decide +kernel

private theorem check70 : Checked batches [164224, 165504, 172288, 180992, 184832, 196928, 197504, 199296, 199936, 203264] := by
  unfold Checked
  decide +kernel

private theorem check80 : Checked batches [230912, 232448, 262152, 262288, 262368, 262944, 263104, 265792, 268032, 268608] := by
  unfold Checked
  decide +kernel

private theorem check90 : Checked batches [268928, 275712, 278544, 278560, 282752, 286784, 294944, 295104, 298624, 299776] := by
  unfold Checked
  decide +kernel

private theorem check100 : Checked batches [304384, 311424, 314368, 327712, 327872, 331840, 332160, 332416, 336000, 345344] := by
  unfold Checked
  decide +kernel

private theorem check110 : Checked batches [346624, 361088, 362752, 365568, 393504, 400384, 403584, 406016, 410752, 411904] := by
  unfold Checked
  decide +kernel

private theorem check120 : Checked batches [418304] := by
  unfold Checked
  decide +kernel

theorem coverage : RowsCover labels table.entries := by
  apply covers linked
  exact finish_check (merge (merge (merge check0 (merge check10 check20)) (merge check30 (merge check40 check50))) (merge (merge check60 (merge check70 check80)) (merge (merge check90 check100) (merge check110 check120)))) (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q717
