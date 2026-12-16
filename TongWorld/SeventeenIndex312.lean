import TongWorld.PackedGroups

/-! # Index for the 3-pivot test at minor size 24 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q312
open Quick Quick.Grouped

private def tree0 : Index := (.fork (.fork (.fork (.leaf (1,0,0)) (.leaf (1,0,0))) (.fork (.leaf (2,0,0)) (.leaf (2,0,0)))) (.fork (.fork (.leaf (4,0,0)) (.leaf (4,0,0))) (.fork (.leaf (8,0,0)) (.leaf (8,0,0)))))
private def tree1 : Index := (.fork (.fork (.leaf (128,32768,32768)) (.leaf (128,32768,32768))) (.fork (.leaf (64,32768,0)) (.fork (.leaf (64,0,32768)) (.leaf (64,4096,0)))))
private def tree2 : Index := (.fork (.fork (.fork (.leaf (16,0,0)) (.leaf (16,0,0))) (.fork (.leaf (32,0,0)) (.leaf (32,0,0)))) tree1)
private def tree3 : Index := (.fork tree0 tree2)
private def tree4 : Index := (.fork (.fork (.leaf (64,8192,0)) (.leaf (512,768,768))) (.fork (.leaf (512,768,768)) (.fork (.leaf (256,32896,32896)) (.leaf (256,32896,32896)))))
private def tree5 : Index := (.fork (.fork (.fork (.leaf (64,0,4096)) (.leaf (64,0,16384))) (.fork (.leaf (64,16384,0)) (.leaf (64,0,8192)))) tree4)
private def tree6 : Index := (.fork (.fork (.leaf (128,32768,1024)) (.leaf (128,1024,32768))) (.fork (.leaf (256,98560,98560)) (.fork (.leaf (256,98560,98560)) (.leaf (16512,768,0)))))
private def tree7 : Index := (.fork (.fork (.fork (.leaf (128,16384,16384)) (.leaf (128,16384,16384))) (.fork (.leaf (64,2048,0)) (.leaf (64,0,2048)))) tree6)
private def tree8 : Index := (.fork tree5 tree7)
private def tree9 : Index := (.fork tree3 tree8)
private def tree10 : Index := (.fork (.fork (.leaf (128,32768,16384)) (.leaf (32896,512,768))) (.fork (.leaf (32896,768,512)) (.fork (.leaf (1152,768,0)) (.leaf (1152,0,768)))))
private def tree11 : Index := (.fork (.fork (.fork (.leaf (16512,0,768)) (.leaf (128,1024,16384))) (.fork (.leaf (128,16384,1024)) (.leaf (128,16384,32768)))) tree10)
private def tree12 : Index := (.fork (.fork (.leaf (8320,256,256)) (.leaf (8320,256,256))) (.fork (.leaf (33024,512,768)) (.fork (.leaf (33024,768,512)) (.leaf (64,0,768)))))
private def tree13 : Index := (.fork (.fork (.fork (.leaf (4224,256,256)) (.leaf (4224,256,256))) (.fork (.leaf (2176,256,256)) (.leaf (2176,256,256)))) tree12)
private def tree14 : Index := (.fork tree11 tree13)
private def tree15 : Index := (.fork (.fork (.leaf (0,1280,1280)) (.leaf (0,128,2304))) (.fork (.leaf (0,2304,128)) (.fork (.leaf (0,128,4352)) (.leaf (0,4352,128)))))
private def tree16 : Index := (.fork (.fork (.fork (.leaf (64,768,0)) (.leaf (0,640,640))) (.fork (.leaf (0,640,640)) (.leaf (0,1280,1280)))) tree15)
private def tree17 : Index := (.fork (.fork (.leaf (0,2304,2304)) (.leaf (0,2304,2304))) (.fork (.leaf (0,128,4224)) (.fork (.leaf (0,4224,128)) (.leaf (0,128,8320)))))
private def tree18 : Index := (.fork (.fork (.fork (.leaf (0,128,8448)) (.leaf (0,8448,128))) (.fork (.leaf (0,128,65920)) (.leaf (0,65920,128)))) tree17)
private def tree19 : Index := (.fork tree16 tree18)
private def tree20 : Index := (.fork tree14 tree19)
private def tree21 : Index := (.fork tree9 tree20)
private def tree22 : Index := (.fork (.fork (.fork (.leaf (0,8320,128)) (.leaf (0,128,2176))) (.fork (.leaf (0,2176,128)) (.leaf (0,1024,1152)))) (.fork (.fork (.leaf (0,1152,1024)) (.leaf (0,768,1280))) (.fork (.leaf (0,1280,768)) (.leaf (0,64,576)))))
private def tree23 : Index := (.fork (.fork (.leaf (0,1088,64)) (.leaf (0,768,16640))) (.fork (.leaf (0,16640,768)) (.fork (.leaf (0,768,65920)) (.leaf (0,65920,768)))))
private def tree24 : Index := (.fork (.fork (.fork (.leaf (0,576,64)) (.leaf (0,64,320))) (.fork (.leaf (0,320,64)) (.leaf (0,64,1088)))) tree23)
private def tree25 : Index := (.fork tree22 tree24)
private def tree26 : Index := (.fork (.fork (.leaf (0,768,2304)) (.leaf (0,2304,768))) (.fork (.leaf (0,33024,32896)) (.fork (.leaf (0,32896,33024)) (.leaf (0,8448,1280)))))
private def tree27 : Index := (.fork (.fork (.fork (.leaf (0,768,4352)) (.leaf (0,4352,768))) (.fork (.leaf (0,768,8448)) (.leaf (0,8448,768)))) tree26)
private def tree28 : Index := (.fork (.fork (.leaf (0,1280,2304)) (.leaf (0,4352,1280))) (.fork (.leaf (0,1280,4352)) (.fork (.leaf (256,8192,73728)) (.leaf (256,73728,8192)))))
private def tree29 : Index := (.fork (.fork (.fork (.leaf (0,1280,8448)) (.leaf (0,2304,4352))) (.fork (.leaf (0,4352,2304)) (.leaf (0,2304,1280)))) tree28)
private def tree30 : Index := (.fork tree27 tree29)
private def tree31 : Index := (.fork tree25 tree30)
private def tree32 : Index := (.fork (.fork (.leaf (0,64,65536)) (.leaf (0,65536,64))) (.fork (.leaf (640,0,64)) (.fork (.leaf (640,64,0)) (.leaf (0,256,24832)))))
private def tree33 : Index := (.fork (.fork (.fork (.leaf (256,16384,81920)) (.leaf (256,81920,16384))) (.fork (.leaf (256,4096,69632)) (.leaf (256,69632,4096)))) tree32)
private def tree34 : Index := (.fork (.fork (.leaf (33024,16640,8192)) (.leaf (33024,8192,2304))) (.fork (.leaf (33024,2304,8192)) (.fork (.leaf (33024,8192,4352)) (.leaf (33024,4352,8192)))))
private def tree35 : Index := (.fork (.fork (.fork (.leaf (0,24832,256)) (.leaf (33024,8192,8448))) (.fork (.leaf (33024,8448,8192)) (.leaf (33024,8192,16640)))) tree34)
private def tree36 : Index := (.fork tree33 tree35)
private def tree37 : Index := (.fork (.fork (.leaf (33024,16384,4352)) (.leaf (33024,4352,16384))) (.fork (.leaf (33024,16384,1280)) (.fork (.leaf (33024,1280,16384)) (.leaf (33024,4096,4352)))))
private def tree38 : Index := (.fork (.fork (.fork (.leaf (33024,16384,16640)) (.leaf (33024,16640,16384))) (.fork (.leaf (33024,16384,2304)) (.leaf (33024,2304,16384)))) tree37)
private def tree39 : Index := (.fork (.fork (.leaf (8192,4352,16640)) (.leaf (0,256,20736))) (.fork (.leaf (0,20736,256)) (.fork (.leaf (0,256,12544)) (.leaf (0,12544,256)))))
private def tree40 : Index := (.fork (.fork (.fork (.leaf (33024,4352,4096)) (.leaf (8192,16640,2304))) (.fork (.leaf (8192,2304,16640)) (.leaf (8192,16640,4352)))) tree39)
private def tree41 : Index := (.fork tree38 tree40)
private def tree42 : Index := (.fork tree36 tree41)
private def tree43 : Index := (.fork tree31 tree42)
private def tree44 : Index := (.fork tree21 tree43)

def table : Index := tree44

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q312
