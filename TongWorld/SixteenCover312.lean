import TongWorld.SixteenTiles312
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 50000000
namespace TongWorld.ArithmeticCuts.TriCut.Q312
open Quick

private theorem check0 : Covered chunks [1, 2] := by
  unfold Covered
  decide +kernel
private theorem check2 : Covered chunks [4, 8] := by
  unfold Covered
  decide +kernel
private theorem check4 : Covered chunks [16, 224] := by
  unfold Covered
  decide +kernel
private theorem check6 : Covered chunks [288, 448] := by
  unfold Covered
  decide +kernel
private theorem check8 : Covered chunks [544, 576] := by
  unfold Covered
  decide +kernel
private theorem check10 : Covered chunks [896, 1056] := by
  unfold Covered
  decide +kernel
private theorem check12 : Covered chunks [1088, 1408] := by
  unfold Covered
  decide +kernel
private theorem check14 : Covered chunks [1664, 1792] := by
  unfold Covered
  decide +kernel
private theorem check16 : Covered chunks [2080, 2112] := by
  unfold Covered
  decide +kernel
private theorem check18 : Covered chunks [2432, 2688] := by
  unfold Covered
  decide +kernel
private theorem check20 : Covered chunks [2816, 3200] := by
  unfold Covered
  decide +kernel
private theorem check22 : Covered chunks [3328, 4128] := by
  unfold Covered
  decide +kernel
private theorem check24 : Covered chunks [4160, 4480] := by
  unfold Covered
  decide +kernel
private theorem check26 : Covered chunks [4736, 4864] := by
  unfold Covered
  decide +kernel
private theorem check28 : Covered chunks [5248, 5376] := by
  unfold Covered
  decide +kernel
private theorem check30 : Covered chunks [6272, 6400] := by
  unfold Covered
  decide +kernel
private theorem check32 : Covered chunks [8224, 8256] := by
  unfold Covered
  decide +kernel
private theorem check34 : Covered chunks [8576, 8832] := by
  unfold Covered
  decide +kernel
private theorem check36 : Covered chunks [8960, 9344] := by
  unfold Covered
  decide +kernel
private theorem check38 : Covered chunks [9472, 10368] := by
  unfold Covered
  decide +kernel
private theorem check40 : Covered chunks [10496, 12416] := by
  unfold Covered
  decide +kernel
private theorem check42 : Covered chunks [12544, 16416] := by
  unfold Covered
  decide +kernel
private theorem check44 : Covered chunks [16576, 16704] := by
  unfold Covered
  decide +kernel
private theorem check46 : Covered chunks [16768, 17024] := by
  unfold Covered
  decide +kernel
private theorem check48 : Covered chunks [17152, 17536] := by
  unfold Covered
  decide +kernel
private theorem check50 : Covered chunks [17664, 18560] := by
  unfold Covered
  decide +kernel
private theorem check52 : Covered chunks [18688, 20608] := by
  unfold Covered
  decide +kernel
private theorem check54 : Covered chunks [20736, 24704] := by
  unfold Covered
  decide +kernel
private theorem check56 : Covered chunks [24832, 32864] := by
  unfold Covered
  decide +kernel
private theorem check58 : Covered chunks [32928, 32960] := by
  unfold Covered
  decide +kernel
private theorem check60 : Covered chunks [33088, 33152] := by
  unfold Covered
  decide +kernel
private theorem check62 : Covered chunks [33408, 33536] := by
  unfold Covered
  decide +kernel
private theorem check64 : Covered chunks [33920, 34048] := by
  unfold Covered
  decide +kernel
private theorem check66 : Covered chunks [34944, 35072] := by
  unfold Covered
  decide +kernel
private theorem check68 : Covered chunks [36992, 37120] := by
  unfold Covered
  decide +kernel
private theorem check70 : Covered chunks [41088, 41216] := by
  unfold Covered
  decide +kernel
private theorem check72 : Covered chunks [49216, 49280] := by
  unfold Covered
  decide +kernel
private theorem check74 : Covered chunks [49408] := by
  unfold Covered
  decide +kernel
theorem coverage : RowsCover labels (chunks.flatten.map keys) := by
  exact Quick.finish (Quick.join (Quick.join (Quick.join (Quick.join (Quick.join check0 check2) (Quick.join check4 check6)) (Quick.join (Quick.join check8 check10) (Quick.join check12 (Quick.join check14 check16)))) (Quick.join (Quick.join (Quick.join check18 check20) (Quick.join check22 (Quick.join check24 check26))) (Quick.join (Quick.join check28 check30) (Quick.join check32 (Quick.join check34 check36))))) (Quick.join (Quick.join (Quick.join (Quick.join check38 check40) (Quick.join check42 check44)) (Quick.join (Quick.join check46 check48) (Quick.join check50 (Quick.join check52 check54)))) (Quick.join (Quick.join (Quick.join check56 check58) (Quick.join check60 (Quick.join check62 check64))) (Quick.join (Quick.join check66 check68) (Quick.join check70 (Quick.join check72 check74)))))) (by decide +kernel)
