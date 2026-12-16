import TongWorld.KeyNineteen

/-! # Counts for the order nineteen tests -/

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen
open HexCert

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 60000 in
theorem nineteen_bank_sizes :
    [(Q212.labels.length,NineteenFive212.records.length,NineteenMixed212.records.length),
     (Q313.labels.length,NineteenFive313.records.length,NineteenMixed313.records.length),
     (Q717.labels.length,NineteenFive717.records.length,NineteenMixed717.records.length),
     (Q818.labels.length,NineteenFive818.records.length,NineteenMixed818.records.length)] =
    [(27,15,12),(39,36,42),(121,274,837),(188,169,948)] := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Nineteen
