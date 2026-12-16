import TongWorld.FastHexBank514A
import TongWorld.FastHexBank514B
import TongWorld.FastHexBank514C

namespace TongWorld.ArithmeticCuts.TriCut.HexCert.Bank514
open Packed

def records : List RawRecord := Bank514A.records ++ Bank514B.records ++ Bank514C.records

theorem checked : records.all (check 16 14) = true := by
  simp only [records,List.all_append,Bank514A.checked,Bank514B.checked,Bank514C.checked,Bool.and_self]

end TongWorld.ArithmeticCuts.TriCut.HexCert.Bank514
