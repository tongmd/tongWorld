import TongWorld.SixteenMarks
import TongWorld.FastHexBank210
import TongWorld.FastHexBank312
import TongWorld.FastHexBank413
import TongWorld.FastHexBank514
import TongWorld.FastHexBank715

/-! # Sizes of the five tables used in the order-sixteen proof -/

namespace TongWorld.ArithmeticCuts.TriCut
open HexCert

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem sixteen_bank_sizes :
    [(Q210.labels.length,Bank210.records.length),
     (Q312.labels.length,Bank312.records.length),
     (Q413.labels.length,Bank413.records.length),
     (Q514.labels.length,Bank514.records.length),
     (Q715.labels.length,Bank715.records.length)] =
    [(15,15),(75,1363),(106,2469),(223,3476),(221,1981)] := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut
