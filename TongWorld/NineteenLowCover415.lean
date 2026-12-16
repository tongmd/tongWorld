import TongWorld.NineteenLowLinks415

/-! # Coverage of the low cases with 4 pivots -/

set_option Elab.async false
set_option maxRecDepth 160000
set_option maxHeartbeats 190000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q415.Low
open Quick Quick.Grouped

private theorem check0 : Checked batches [1, 2, 4, 8, 16, 160, 288, 448, 1088, 1920, 2080, 2112, 2432, 2688, 3200, 3840, 4672, 4864, 5376, 5632, 6272, 6400, 6656, 7168, 8256, 8960, 9472, 9728, 10368, 10496, 10752, 11264, 12416, 12544, 12800, 13312] := by
  unfold Checked
  decide +kernel

private theorem check36 : Checked batches [16416, 16448, 17024, 17152, 17664, 17920, 18688, 18944, 19456, 20736, 20992, 21504, 24832, 25600, 32800, 32832, 33408, 34048, 34304, 35072, 35328, 35840, 37120, 37888, 41216, 41984, 49280, 49408, 50176, 57856, 65568, 65600, 65920, 66688, 67328, 67712] := by
  unfold Checked
  decide +kernel

private theorem check72 : Checked batches [67840, 68096, 68608, 69760, 69888, 70656, 73856, 73984, 74752, 82176, 82944, 90624, 98560, 99328, 102912, 107008, 115200, 131104, 131136, 131456, 132736, 132864, 133248, 133376, 134656, 135296, 135424, 136192, 139392, 139520, 140288, 147712, 148480, 156160, 163968, 164608] := by
  unfold Checked
  decide +kernel

private theorem check108 : Checked batches [168448, 172544, 180736, 196736, 197376, 197888, 198144, 201216, 205312, 213504, 229888, 262176, 262336, 262464, 263040, 263552, 263808, 263936, 264960, 265472, 265728, 266368, 270464, 278656, 287232, 295040, 295680, 299520, 303616, 311808, 327808, 328448, 328960, 329216, 332288, 336384] := by
  unfold Checked
  decide +kernel

private theorem check144 : Checked batches [344576, 360960, 393856, 393984, 394368, 394496, 394752, 395776, 396288, 397824, 401920, 410112, 426240, 426496, 427008, 459008, 459264, 459776] := by
  unfold Checked
  decide +kernel

theorem coverage : RectRowsCover labels labels labels table.entries := by
  apply covers_rect linked
  have hh := (merge (merge check0 check36) (merge check72 (merge check108 check144)))
  exact hh

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q415.Low
