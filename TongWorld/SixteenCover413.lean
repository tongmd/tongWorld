import TongWorld.SixteenTiles413
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 50000000
namespace TongWorld.ArithmeticCuts.TriCut.Q413
open Quick

private theorem check0 : Covered chunks [1, 2] := by
  unfold Covered
  decide +kernel
private theorem check2 : Covered chunks [4, 8] := by
  unfold Covered
  decide +kernel
private theorem check4 : Covered chunks [112, 144] := by
  unfold Covered
  decide +kernel
private theorem check6 : Covered chunks [272, 352] := by
  unfold Covered
  decide +kernel
private theorem check8 : Covered chunks [528, 608] := by
  unfold Covered
  decide +kernel
private theorem check10 : Covered chunks [672, 800] := by
  unfold Covered
  decide +kernel
private theorem check12 : Covered chunks [960, 1120] := by
  unfold Covered
  decide +kernel
private theorem check14 : Covered chunks [1184, 1216] := by
  unfold Covered
  decide +kernel
private theorem check16 : Covered chunks [1312, 1344] := by
  unfold Covered
  decide +kernel
private theorem check18 : Covered chunks [1920, 2080] := by
  unfold Covered
  decide +kernel
private theorem check20 : Covered chunks [2128, 2240] := by
  unfold Covered
  decide +kernel
private theorem check22 : Covered chunks [2368, 2432] := by
  unfold Covered
  decide +kernel
private theorem check24 : Covered chunks [3136, 3200] := by
  unfold Covered
  decide +kernel
private theorem check26 : Covered chunks [3328, 4112] := by
  unfold Covered
  decide +kernel
private theorem check28 : Covered chunks [4128, 4288] := by
  unfold Covered
  decide +kernel
private theorem check30 : Covered chunks [4864, 5184] := by
  unfold Covered
  decide +kernel
private theorem check32 : Covered chunks [5248, 5376] := by
  unfold Covered
  decide +kernel
private theorem check34 : Covered chunks [6208, 6272] := by
  unfold Covered
  decide +kernel
private theorem check36 : Covered chunks [6400, 8208] := by
  unfold Covered
  decide +kernel
private theorem check38 : Covered chunks [8352, 8512] := by
  unfold Covered
  decide +kernel
private theorem check40 : Covered chunks [8736, 8768] := by
  unfold Covered
  decide +kernel
private theorem check42 : Covered chunks [8832, 8960] := by
  unfold Covered
  decide +kernel
private theorem check44 : Covered chunks [9248, 9280] := by
  unfold Covered
  decide +kernel
private theorem check46 : Covered chunks [9344, 10304] := by
  unfold Covered
  decide +kernel
private theorem check48 : Covered chunks [10496, 12416] := by
  unfold Covered
  decide +kernel
private theorem check50 : Covered chunks [12544, 16464] := by
  unfold Covered
  decide +kernel
private theorem check52 : Covered chunks [16608, 16672] := by
  unfold Covered
  decide +kernel
private theorem check54 : Covered chunks [16832, 16960] := by
  unfold Covered
  decide +kernel
private theorem check56 : Covered chunks [17280, 17424] := by
  unfold Covered
  decide +kernel
private theorem check58 : Covered chunks [17440, 17472] := by
  unfold Covered
  decide +kernel
private theorem check60 : Covered chunks [17536, 17664] := by
  unfold Covered
  decide +kernel
private theorem check62 : Covered chunks [18448, 18496] := by
  unfold Covered
  decide +kernel
private theorem check64 : Covered chunks [18560, 18688] := by
  unfold Covered
  decide +kernel
private theorem check66 : Covered chunks [20544, 20608] := by
  unfold Covered
  decide +kernel
private theorem check68 : Covered chunks [20736, 24608] := by
  unfold Covered
  decide +kernel
private theorem check70 : Covered chunks [24768, 24960] := by
  unfold Covered
  decide +kernel
private theorem check72 : Covered chunks [32992, 33184] := by
  unfold Covered
  decide +kernel
private theorem check74 : Covered chunks [33216, 33312] := by
  unfold Covered
  decide +kernel
private theorem check76 : Covered chunks [33472, 33600] := by
  unfold Covered
  decide +kernel
private theorem check78 : Covered chunks [33664, 33808] := by
  unfold Covered
  decide +kernel
private theorem check80 : Covered chunks [34176, 34368] := by
  unfold Covered
  decide +kernel
private theorem check82 : Covered chunks [34432, 34560] := by
  unfold Covered
  decide +kernel
private theorem check84 : Covered chunks [35392, 35456] := by
  unfold Covered
  decide +kernel
private theorem check86 : Covered chunks [35584, 36928] := by
  unfold Covered
  decide +kernel
private theorem check88 : Covered chunks [37248, 37504] := by
  unfold Covered
  decide +kernel
private theorem check90 : Covered chunks [40992, 41152] := by
  unfold Covered
  decide +kernel
private theorem check92 : Covered chunks [41344, 42240] := by
  unfold Covered
  decide +kernel
private theorem check94 : Covered chunks [43136, 49200] := by
  unfold Covered
  decide +kernel
private theorem check96 : Covered chunks [49248, 49312] := by
  unfold Covered
  decide +kernel
private theorem check98 : Covered chunks [49344, 49472] := by
  unfold Covered
  decide +kernel
private theorem check100 : Covered chunks [49536, 49792] := by
  unfold Covered
  decide +kernel
private theorem check102 : Covered chunks [49920, 57408] := by
  unfold Covered
  decide +kernel
private theorem check104 : Covered chunks [57472, 57600] := by
  unfold Covered
  decide +kernel
theorem coverage : RowsCover labels (chunks.flatten.map keys) := by
  exact Quick.finish (Quick.join (Quick.join (Quick.join (Quick.join (Quick.join check0 (Quick.join check2 check4)) (Quick.join check6 (Quick.join check8 check10))) (Quick.join (Quick.join check12 (Quick.join check14 check16)) (Quick.join (Quick.join check18 check20) (Quick.join check22 check24)))) (Quick.join (Quick.join (Quick.join check26 (Quick.join check28 check30)) (Quick.join check32 (Quick.join check34 check36))) (Quick.join (Quick.join check38 (Quick.join check40 check42)) (Quick.join (Quick.join check44 check46) (Quick.join check48 check50))))) (Quick.join (Quick.join (Quick.join (Quick.join check52 (Quick.join check54 check56)) (Quick.join check58 (Quick.join check60 check62))) (Quick.join (Quick.join check64 (Quick.join check66 check68)) (Quick.join (Quick.join check70 check72) (Quick.join check74 check76)))) (Quick.join (Quick.join (Quick.join check78 (Quick.join check80 check82)) (Quick.join (Quick.join check84 check86) (Quick.join check88 check90))) (Quick.join (Quick.join check92 (Quick.join check94 check96)) (Quick.join (Quick.join check98 check100) (Quick.join check102 check104)))))) (by decide +kernel)
