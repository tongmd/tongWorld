import TongWorld.NineteenFive415A
import TongWorld.NineteenFive415B

/-! # Five-bit records for 4 pivots and minors of size 30 at order 19 -/

namespace TongWorld.ArithmeticCuts.TriCut.HexCert.NineteenFive415
open Packed

def records : List RawRecord :=
  NineteenFive415A.records ++ NineteenFive415B.records

theorem checked : records.all (check32 19 15) = true := by
  simp only [records,List.all_append,NineteenFive415A.checked, NineteenFive415B.checked,Bool.and_self]

end TongWorld.ArithmeticCuts.TriCut.HexCert.NineteenFive415
