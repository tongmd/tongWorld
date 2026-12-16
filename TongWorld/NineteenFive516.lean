import TongWorld.NineteenFive516A
import TongWorld.NineteenFive516B

/-! # Five-bit records for 5 pivots and minors of size 32 at order 19 -/

namespace TongWorld.ArithmeticCuts.TriCut.HexCert.NineteenFive516
open Packed

def records : List RawRecord :=
  NineteenFive516A.records ++ NineteenFive516B.records

theorem checked : records.all (check32 19 16) = true := by
  simp only [records,List.all_append,NineteenFive516A.checked, NineteenFive516B.checked,Bool.and_self]

end TongWorld.ArithmeticCuts.TriCut.HexCert.NineteenFive516
