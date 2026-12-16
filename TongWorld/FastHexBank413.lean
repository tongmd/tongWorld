import TongWorld.FastHexBank413A
import TongWorld.FastHexBank413B

namespace TongWorld.ArithmeticCuts.TriCut.HexCert.Bank413
open Packed

def records : List RawRecord := Bank413A.records ++ Bank413B.records

theorem checked : records.all (check 16 13) = true := by
  simp only [records,List.all_append,Bank413A.checked,Bank413B.checked,Bool.and_self]

end TongWorld.ArithmeticCuts.TriCut.HexCert.Bank413
