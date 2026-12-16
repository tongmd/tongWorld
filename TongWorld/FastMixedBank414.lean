import TongWorld.FastMixedBank414A
import TongWorld.FastMixedBank414B

/-! # Five-bit mixed records for 4 pivots and minors of size 28 at order 17 -/

namespace TongWorld.ArithmeticCuts.TriCut.HexCert.MixedBank414
open Packed

def records : List RawRecord :=
  MixedBank414A.records ++ MixedBank414B.records

theorem checked : records.all (Mixed.check32 17 14) = true := by
  simp only [records,List.all_append,MixedBank414A.checked, MixedBank414B.checked,Bool.and_self]

end TongWorld.ArithmeticCuts.TriCut.HexCert.MixedBank414
