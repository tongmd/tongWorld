import TongWorld.QuickStride
import TongWorld.PackedRect
import TongWorld.NineteenLabels

/-! # Masks for the slim cases with 4 pivots -/

set_option Elab.async false
set_option maxRecDepth 160000
set_option maxHeartbeats 190000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q415.Slim
open Quick Quick.Grouped

private theorem nonempty : 0 < slim.length := by decide +kernel

def a0 : Factor slim := strided nonempty 0 0x7fffffffffffff (by decide +kernel)
def a512 : Factor slim := strided nonempty 512 0x16e5b96e5b96ef (by decide +kernel)
def a1024 : Factor slim := strided nonempty 1024 0x2b6adab6adab77 (by decide +kernel)
def a1536 : Factor slim := strided nonempty 1536 0x2609826098267 (by decide +kernel)
def a2048 : Factor slim := strided nonempty 2048 0x4db36cdb36cdbb (by decide +kernel)
def a2560 : Factor slim := strided nonempty 2560 0x4a1284a1284ab (by decide +kernel)
def a3072 : Factor slim := strided nonempty 3072 0x9224892248933 (by decide +kernel)
def a3584 : Factor slim := strided nonempty 3584 0x200802008023 (by decide +kernel)
def a4096 : Factor slim := strided nonempty 4096 0x71dc771dc771dd (by decide +kernel)
def a4608 : Factor slim := strided nonempty 4608 0x10c4310c4310cd (by decide +kernel)
def a5120 : Factor slim := strided nonempty 5120 0x21485214852155 (by decide +kernel)
def a5632 : Factor slim := strided nonempty 5632 0x401004010045 (by decide +kernel)
def a6144 : Factor slim := strided nonempty 6144 0x41906419064199 (by decide +kernel)
def a6656 : Factor slim := strided nonempty 6656 0x802008020089 (by decide +kernel)
def a7168 : Factor slim := strided nonempty 7168 0x1004010040111 (by decide +kernel)
def a8192 : Factor slim := strided nonempty 8192 0x7e1f87e1f87e1e (by decide +kernel)
def a8704 : Factor slim := strided nonempty 8704 0x1605816058160e (by decide +kernel)
def a9216 : Factor slim := strided nonempty 9216 0x2a0a82a0a82a16 (by decide +kernel)
def a9728 : Factor slim := strided nonempty 9728 0x2008020080206 (by decide +kernel)
def a10240 : Factor slim := strided nonempty 10240 0x4c1304c1304c1a (by decide +kernel)
def a10752 : Factor slim := strided nonempty 10752 0x401004010040a (by decide +kernel)
def a11264 : Factor slim := strided nonempty 11264 0x8020080200812 (by decide +kernel)
def a12288 : Factor slim := strided nonempty 12288 0x701c0701c0701c (by decide +kernel)
def a12800 : Factor slim := strided nonempty 12800 0x1004010040100c (by decide +kernel)
def a13312 : Factor slim := strided nonempty 13312 0x20080200802014 (by decide +kernel)
def a14336 : Factor slim := strided nonempty 14336 0x40100401004018 (by decide +kernel)
def a17408 : Factor slim := strided nonempty 17408 0x2b60 (by decide +kernel)
def a17920 : Factor slim := strided nonempty 17920 0x260 (by decide +kernel)
def a18432 : Factor slim := strided nonempty 18432 0x4da0 (by decide +kernel)
def a20480 : Factor slim := strided nonempty 20480 0x71c0 (by decide +kernel)
def a21504 : Factor slim := strided nonempty 21504 0x2140 (by decide +kernel)
def a22528 : Factor slim := strided nonempty 22528 0x4180 (by decide +kernel)
def a25088 : Factor slim := strided nonempty 25088 0x1600 (by decide +kernel)
def a28672 : Factor slim := strided nonempty 28672 0x7000 (by decide +kernel)
def a30720 : Factor slim := strided nonempty 30720 0x4000 (by decide +kernel)
def a33280 : Factor slim := strided nonempty 33280 0x5b8000 (by decide +kernel)
def a33792 : Factor slim := strided nonempty 33792 0xad8000 (by decide +kernel)
def a34304 : Factor slim := strided nonempty 34304 0x98000 (by decide +kernel)
def a34816 : Factor slim := strided nonempty 34816 0x1368000 (by decide +kernel)
def a37376 : Factor slim := strided nonempty 37376 0x430000 (by decide +kernel)
def a40960 : Factor slim := strided nonempty 40960 0x1f80000 (by decide +kernel)
def a43008 : Factor slim := strided nonempty 43008 0x1300000 (by decide +kernel)
def a45056 : Factor slim := strided nonempty 45056 0x1c00000 (by decide +kernel)
def a47104 : Factor slim := strided nonempty 47104 0x1000000 (by decide +kernel)
def a66048 : Factor slim := strided nonempty 66048 0x16e000000 (by decide +kernel)
def a67584 : Factor slim := strided nonempty 67584 0x4da000000 (by decide +kernel)
def a68096 : Factor slim := strided nonempty 68096 0x4a000000 (by decide +kernel)
def a68608 : Factor slim := strided nonempty 68608 0x92000000 (by decide +kernel)
def a69632 : Factor slim := strided nonempty 69632 0x71c000000 (by decide +kernel)
def a70144 : Factor slim := strided nonempty 70144 0x10c000000 (by decide +kernel)
def a70656 : Factor slim := strided nonempty 70656 0x214000000 (by decide +kernel)
def a71680 : Factor slim := strided nonempty 71680 0x418000000 (by decide +kernel)
def a74240 : Factor slim := strided nonempty 74240 0x160000000 (by decide +kernel)
def a74752 : Factor slim := strided nonempty 74752 0x2a0000000 (by decide +kernel)
def a77824 : Factor slim := strided nonempty 77824 0x700000000 (by decide +kernel)
def a131584 : Factor slim := strided nonempty 131584 0x5b800000000 (by decide +kernel)
def a133120 : Factor slim := strided nonempty 133120 0x136800000000 (by decide +kernel)
def a134144 : Factor slim := strided nonempty 134144 0x24800000000 (by decide +kernel)
def a135168 : Factor slim := strided nonempty 135168 0x1c7000000000 (by decide +kernel)
def a136192 : Factor slim := strided nonempty 136192 0x85000000000 (by decide +kernel)
def a139264 : Factor slim := strided nonempty 139264 0x1f8000000000 (by decide +kernel)
def a139776 : Factor slim := strided nonempty 139776 0x58000000000 (by decide +kernel)
def a140288 : Factor slim := strided nonempty 140288 0xa8000000000 (by decide +kernel)
def a141312 : Factor slim := strided nonempty 141312 0x130000000000 (by decide +kernel)
def a143360 : Factor slim := strided nonempty 143360 0x1c0000000000 (by decide +kernel)
def a145408 : Factor slim := strided nonempty 145408 0x100000000000 (by decide +kernel)
def a265216 : Factor slim := strided nonempty 265216 0x9200000000000 (by decide +kernel)
def a274432 : Factor slim := strided nonempty 274432 0x70000000000000 (by decide +kernel)
def a276480 : Factor slim := strided nonempty 276480 0x40000000000000 (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q415.Slim
