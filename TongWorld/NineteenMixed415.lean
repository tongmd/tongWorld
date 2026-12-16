import TongWorld.NineteenMixed415A
import TongWorld.NineteenMixed415B
import TongWorld.NineteenMixed415C

/-! # Five-bit mixed records for 4 pivots and minors of size 30 at order 19 -/

namespace TongWorld.ArithmeticCuts.TriCut.HexCert.NineteenMixed415
open Packed

def records : List RawRecord :=
  NineteenMixed415A.records ++ NineteenMixed415B.records ++ NineteenMixed415C.records

theorem checked : records.all (Mixed.check32 19 15) = true := by
  simp only [records,List.all_append,NineteenMixed415A.checked, NineteenMixed415B.checked, NineteenMixed415C.checked,Bool.and_self]

end TongWorld.ArithmeticCuts.TriCut.HexCert.NineteenMixed415
