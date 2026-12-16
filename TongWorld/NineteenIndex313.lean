import TongWorld.PackedGroups

/-! # Index for the 3-pivot test at minor size 26 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q313
open Quick Quick.Grouped

private def tree0 : Index := (.fork (.fork (.leaf (4,0,0)) (.leaf (4,0,0))) (.fork (.leaf (8,0,0)) (.fork (.leaf (8,0,0)) (.leaf (16,0,0)))))
private def tree1 : Index := (.fork (.fork (.fork (.leaf (1,0,0)) (.leaf (1,0,0))) (.fork (.leaf (2,0,0)) (.leaf (2,0,0)))) tree0)
private def tree2 : Index := (.fork (.fork (.leaf (16,0,0)) (.leaf (32,0,0))) (.fork (.leaf (32,0,0)) (.fork (.leaf (64,0,0)) (.leaf (64,0,0)))))
private def tree3 : Index := (.fork (.fork (.leaf (1024,1536,1536)) (.leaf (1024,1536,1536))) (.fork (.leaf (131328,1024,1536)) (.fork (.leaf (131328,1536,1024)) (.leaf (512,131328,131328)))))
private def tree4 : Index := (.fork tree2 tree3)
private def tree5 : Index := (.fork tree1 tree4)
private def tree6 : Index := (.fork (.fork (.leaf (512,131328,131328)) (.leaf (512,65792,65792))) (.fork (.leaf (512,65792,65792)) (.fork (.leaf (128,131072,0)) (.leaf (128,0,131072)))))
private def tree7 : Index := (.fork (.fork (.leaf (128,0,16384)) (.leaf (128,16384,0))) (.fork (.leaf (512,393728,393728)) (.fork (.leaf (512,393728,393728)) (.leaf (8448,512,512)))))
private def tree8 : Index := (.fork tree6 tree7)
private def tree9 : Index := (.fork (.fork (.leaf (8448,512,512)) (.leaf (4352,512,512))) (.fork (.leaf (4352,512,512)) (.fork (.leaf (33024,512,512)) (.leaf (33024,512,512)))))
private def tree10 : Index := (.fork (.fork (.leaf (128,0,65536)) (.leaf (128,65536,0))) (.fork (.leaf (128,0,8192)) (.fork (.leaf (128,8192,0)) (.leaf (16640,512,512)))))
private def tree11 : Index := (.fork tree9 tree10)
private def tree12 : Index := (.fork tree8 tree11)
private def tree13 : Index := (.fork tree5 tree12)
private def tree14 : Index := (.fork (.fork (.leaf (256,65536,65536)) (.leaf (256,131072,131072))) (.fork (.leaf (256,131072,131072)) (.fork (.leaf (128,0,32768)) (.leaf (128,32768,0)))))
private def tree15 : Index := (.fork (.fork (.fork (.leaf (16640,512,512)) (.leaf (128,0,4096))) (.fork (.leaf (128,4096,0)) (.leaf (256,65536,65536)))) tree14)
private def tree16 : Index := (.fork (.fork (.leaf (65792,1536,0)) (.leaf (65792,0,1536))) (.fork (.leaf (1152,1152,0)) (.fork (.leaf (1152,0,1152)) (.leaf (512,328192,131072)))))
private def tree17 : Index := (.fork (.fork (.leaf (512,131072,328192)) (.leaf (2304,1536,0))) (.fork (.leaf (2304,0,1536)) (.fork (.leaf (512,98816,98816)) (.leaf (512,98816,98816)))))
private def tree18 : Index := (.fork tree16 tree17)
private def tree19 : Index := (.fork tree15 tree18)
private def tree20 : Index := (.fork (.fork (.leaf (256,131072,2048)) (.leaf (256,2048,131072))) (.fork (.leaf (131584,1024,1536)) (.fork (.leaf (131584,1536,1024)) (.leaf (512,49664,49664)))))
private def tree21 : Index := (.fork (.fork (.leaf (512,49664,49664)) (.leaf (33280,2560,512))) (.fork (.leaf (33280,512,2560)) (.fork (.leaf (512,279040,131072)) (.leaf (512,131072,279040)))))
private def tree22 : Index := (.fork tree20 tree21)
private def tree23 : Index := (.fork (.fork (.leaf (512,279040,65536)) (.leaf (512,65536,279040))) (.fork (.leaf (512,328192,32768)) (.fork (.leaf (512,32768,328192)) (.leaf (0,33280,256)))))
private def tree24 : Index := (.fork (.fork (.leaf (0,256,33280)) (.leaf (0,256,4352))) (.fork (.leaf (0,4352,256)) (.fork (.leaf (0,256,33024)) (.leaf (0,33024,256)))))
private def tree25 : Index := (.fork tree23 tree24)
private def tree26 : Index := (.fork tree22 tree25)
private def tree27 : Index := (.fork tree19 tree26)
private def tree28 : Index := (.fork tree13 tree27)
private def tree29 : Index := (.fork (.fork (.leaf (0,16896,256)) (.leaf (0,256,16896))) (.fork (.leaf (0,8704,8704)) (.fork (.leaf (0,8704,8704)) (.leaf (128,0,1536)))))
private def tree30 : Index := (.fork (.fork (.fork (.leaf (0,256,8448)) (.leaf (0,8448,256))) (.fork (.leaf (0,128,640)) (.leaf (0,640,128)))) tree29)
private def tree31 : Index := (.fork (.fork (.leaf (128,1536,0)) (.leaf (0,4608,4608))) (.fork (.leaf (0,4608,4608)) (.fork (.leaf (0,256,16640)) (.leaf (0,16640,256)))))
private def tree32 : Index := (.fork (.fork (.leaf (0,1280,1280)) (.leaf (0,1280,1280))) (.fork (.leaf (0,128,262144)) (.fork (.leaf (0,262144,128)) (.leaf (0,2560,2560)))))
private def tree33 : Index := (.fork tree31 tree32)
private def tree34 : Index := (.fork tree30 tree33)
private def tree35 : Index := (.fork (.fork (.leaf (0,2560,2560)) (.leaf (0,256,4608))) (.fork (.leaf (0,4608,256)) (.fork (.leaf (8704,0,1536)) (.leaf (8704,1536,0)))))
private def tree36 : Index := (.fork (.fork (.leaf (8704,0,4608)) (.leaf (8704,4608,0))) (.fork (.leaf (0,1536,4608)) (.fork (.leaf (0,4608,1536)) (.leaf (0,256,262912)))))
private def tree37 : Index := (.fork tree35 tree36)
private def tree38 : Index := (.fork (.fork (.leaf (0,262912,256)) (.leaf (1280,0,65536))) (.fork (.leaf (1280,65536,0)) (.fork (.leaf (0,128,2176)) (.leaf (0,2176,128)))))
private def tree39 : Index := (.fork (.fork (.leaf (262144,1536,1536)) (.leaf (262144,1536,1536))) (.fork (.leaf (2560,0,1536)) (.fork (.leaf (2560,1536,0)) (.leaf (0,131328,131584)))))
private def tree40 : Index := (.fork tree38 tree39)
private def tree41 : Index := (.fork tree37 tree40)
private def tree42 : Index := (.fork tree34 tree41)
private def tree43 : Index := (.fork (.fork (.leaf (2560,4608,0)) (.leaf (0,2048,2304))) (.fork (.leaf (0,2304,2048)) (.fork (.leaf (8704,0,256)) (.leaf (8704,256,0)))))
private def tree44 : Index := (.fork (.fork (.fork (.leaf (0,131584,131328)) (.leaf (8704,0,2560))) (.fork (.leaf (8704,2560,0)) (.leaf (2560,0,4608)))) tree43)
private def tree45 : Index := (.fork (.fork (.leaf (2048,0,1280)) (.leaf (2048,1280,0))) (.fork (.leaf (33280,0,1536)) (.fork (.leaf (33280,1536,0)) (.leaf (0,16896,4608)))))
private def tree46 : Index := (.fork (.fork (.leaf (0,4608,16896)) (.leaf (0,512,197120))) (.fork (.leaf (0,197120,512)) (.fork (.leaf (512,65536,327680)) (.leaf (512,327680,65536)))))
private def tree47 : Index := (.fork tree45 tree46)
private def tree48 : Index := (.fork tree44 tree47)
private def tree49 : Index := (.fork (.fork (.leaf (512,32768,294912)) (.leaf (512,294912,32768))) (.fork (.leaf (512,16384,278528)) (.fork (.leaf (512,278528,16384)) (.leaf (0,66048,256)))))
private def tree50 : Index := (.fork (.fork (.leaf (0,256,66048)) (.leaf (0,1536,262912))) (.fork (.leaf (0,262912,1536)) (.fork (.leaf (8192,33280,131584)) (.leaf (8192,131584,33280)))))
private def tree51 : Index := (.fork tree49 tree50)
private def tree52 : Index := (.fork (.fork (.leaf (32768,131584,4608)) (.leaf (32768,4608,131584))) (.fork (.leaf (0,512,147968)) (.fork (.leaf (0,147968,512)) (.leaf (0,512,82432)))))
private def tree53 : Index := (.fork (.fork (.leaf (0,82432,512)) (.leaf (131584,32768,33280))) (.fork (.leaf (131584,33280,32768)) (.fork (.leaf (8192,33280,16896)) (.leaf (8192,16896,33280)))))
private def tree54 : Index := (.fork tree52 tree53)
private def tree55 : Index := (.fork tree51 tree54)
private def tree56 : Index := (.fork tree48 tree55)
private def tree57 : Index := (.fork tree42 tree56)
private def tree58 : Index := (.fork tree28 tree57)

def table : Index := tree58

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q313
