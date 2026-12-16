import TongWorld.KeySeventeen
import TongWorld.SeventeenFinalBank

/-! # Numbers of labels and stored records at order seventeen -/

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen
open HexCert

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 40000 in
theorem seventeen_bank_sizes :
    [(Q211.labels.length,FiveBank211.records.length,MixedBank211.records.length),
     (Q312.labels.length,FiveBank312.records.length,MixedBank312.records.length),
     (Q615.labels.length,FiveBank615.records.length,MixedBank615.records.length),
     (Q716.labels.length,FiveBank716.records.length,MixedBank716.records.length),
     (Q414.labels.length,FiveBank414.records.length,MixedBank414.records.length)] =
    [(24,13,11),(35,26,45),(79,174,410),(119,95,495),(152,637,1299)] ∧
    (Q414.early.length,Q414.high.length,Q414.slim.length,Q414.short.length,exceptional.length) =
    (91,126,45,15,19) := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Seventeen
