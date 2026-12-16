import TongWorld.NineteenMixed516A
import TongWorld.NineteenMixed516B
import TongWorld.NineteenMixed516C

/-! # Five-bit mixed records for 5 pivots and minors of size 32 at order 19 -/

namespace TongWorld.ArithmeticCuts.TriCut.HexCert.NineteenMixed516
open Packed

def records : List RawRecord :=
  NineteenMixed516A.records ++ NineteenMixed516B.records ++ NineteenMixed516C.records

theorem checked : records.all (Mixed.check32 19 16) = true := by
  simp only [records,List.all_append,NineteenMixed516A.checked, NineteenMixed516B.checked, NineteenMixed516C.checked,Bool.and_self]

end TongWorld.ArithmeticCuts.TriCut.HexCert.NineteenMixed516
