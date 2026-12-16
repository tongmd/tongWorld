import TongWorld.PackedGroups

/-! # Index for the 2-pivot test at minor size 22 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q211
open Quick Quick.Grouped

private def tree0 : Index := (.fork (.fork (.leaf (1,0,0)) (.fork (.leaf (1,0,0)) (.leaf (2,0,0)))) (.fork (.leaf (2,0,0)) (.fork (.leaf (4,0,0)) (.leaf (4,0,0)))))
private def tree1 : Index := (.fork (.fork (.leaf (8,0,0)) (.fork (.leaf (8,0,0)) (.leaf (16,0,0)))) (.fork (.leaf (16,0,0)) (.fork (.leaf (32,0,0)) (.leaf (32,0,0)))))
private def tree2 : Index := (.fork tree0 tree1)
private def tree3 : Index := (.fork (.fork (.leaf (64,0,0)) (.fork (.leaf (64,0,0)) (.leaf (128,1024,0)))) (.fork (.leaf (128,0,1024)) (.fork (.leaf (128,2048,0)) (.leaf (128,0,2048)))))
private def tree4 : Index := (.fork (.fork (.leaf (128,4096,0)) (.fork (.leaf (128,0,4096)) (.leaf (128,8192,0)))) (.fork (.leaf (128,0,8192)) (.fork (.leaf (128,16384,0)) (.leaf (128,0,16384)))))
private def tree5 : Index := (.fork tree3 tree4)
private def tree6 : Index := (.fork tree2 tree5)
private def tree7 : Index := (.fork (.fork (.leaf (128,32768,0)) (.fork (.leaf (128,0,32768)) (.leaf (128,0,65536)))) (.fork (.leaf (128,65536,0)) (.fork (.leaf (256,65536,65792)) (.leaf (256,65792,65536)))))
private def tree8 : Index := (.fork (.fork (.leaf (0,512,768)) (.fork (.leaf (0,768,512)) (.leaf (0,128,384)))) (.fork (.leaf (0,384,128)) (.fork (.leaf (0,256,8448)) (.leaf (0,8448,256)))))
private def tree9 : Index := (.fork tree7 tree8)
private def tree10 : Index := (.fork (.fork (.leaf (0,256,1280)) (.fork (.leaf (0,1280,256)) (.leaf (0,256,33024)))) (.fork (.leaf (0,33024,256)) (.fork (.leaf (0,256,4352)) (.leaf (0,4352,256)))))
private def tree11 : Index := (.fork (.fork (.leaf (0,256,2304)) (.fork (.leaf (0,2304,256)) (.leaf (0,256,16640)))) (.fork (.leaf (0,16640,256)) (.fork (.leaf (0,128,640)) (.leaf (0,640,128)))))
private def tree12 : Index := (.fork tree10 tree11)
private def tree13 : Index := (.fork tree9 tree12)
private def tree14 : Index := (.fork tree6 tree13)

def table : Index := tree14

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q211
