import TongWorld.PackedGroups

/-! # Index for the 2-pivot test at minor size 24 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q212
open Quick Quick.Grouped

private def tree0 : Index := (.fork (.fork (.leaf (1,0,0)) (.fork (.leaf (1,0,0)) (.leaf (2,0,0)))) (.fork (.leaf (2,0,0)) (.fork (.leaf (4,0,0)) (.leaf (4,0,0)))))
private def tree1 : Index := (.fork (.fork (.leaf (8,0,0)) (.fork (.leaf (8,0,0)) (.leaf (16,0,0)))) (.fork (.fork (.leaf (16,0,0)) (.leaf (32,0,0))) (.fork (.leaf (32,0,0)) (.leaf (64,0,0)))))
private def tree2 : Index := (.fork tree0 tree1)
private def tree3 : Index := (.fork (.fork (.leaf (64,0,0)) (.fork (.leaf (128,0,0)) (.leaf (128,0,0)))) (.fork (.fork (.leaf (256,65536,0)) (.leaf (256,0,65536))) (.fork (.leaf (256,8192,0)) (.leaf (256,0,8192)))))
private def tree4 : Index := (.fork (.fork (.leaf (256,2048,0)) (.fork (.leaf (256,0,2048)) (.leaf (256,131072,0)))) (.fork (.fork (.leaf (256,0,131072)) (.leaf (256,16384,0))) (.fork (.leaf (256,0,16384)) (.leaf (256,4096,0)))))
private def tree5 : Index := (.fork tree3 tree4)
private def tree6 : Index := (.fork tree2 tree5)
private def tree7 : Index := (.fork (.fork (.leaf (256,0,4096)) (.fork (.leaf (256,32768,0)) (.leaf (256,0,32768)))) (.fork (.leaf (0,512,4608)) (.fork (.leaf (0,4608,512)) (.leaf (0,256,262144)))))
private def tree8 : Index := (.fork (.fork (.leaf (0,262144,256)) (.fork (.leaf (0,512,33280)) (.leaf (0,33280,512)))) (.fork (.fork (.leaf (0,1024,1536)) (.leaf (0,1536,1024))) (.fork (.leaf (0,512,131584)) (.leaf (0,131584,512)))))
private def tree9 : Index := (.fork tree7 tree8)
private def tree10 : Index := (.fork (.fork (.leaf (0,512,8704)) (.fork (.leaf (0,8704,512)) (.leaf (0,512,2560)))) (.fork (.fork (.leaf (0,2560,512)) (.leaf (0,512,66048))) (.fork (.leaf (0,66048,512)) (.leaf (0,256,768)))))
private def tree11 : Index := (.fork (.fork (.leaf (0,768,256)) (.fork (.leaf (0,512,16896)) (.leaf (0,16896,512)))) (.fork (.fork (.leaf (0,256,1280)) (.leaf (0,1280,256))) (.fork (.leaf (512,262144,262656)) (.leaf (512,262656,262144)))))
private def tree12 : Index := (.fork tree10 tree11)
private def tree13 : Index := (.fork tree9 tree12)
private def tree14 : Index := (.fork tree6 tree13)

def table : Index := tree14

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q212
