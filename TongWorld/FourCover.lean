import TongWorld.TriMask

/-! # A finite covering argument for the eighth coefficient at rank four -/

namespace TongWorld.ArithmeticCuts.TriCut.Four
/- Each mask is either the zero coordinate or four of the other seven. -/

def labels : List ℕ := [1, 30, 46, 54, 58, 60, 78, 86, 90, 92, 102, 106, 108, 114, 116, 120,
  142, 150, 154, 156, 166, 170, 172, 178, 180, 184, 198, 202, 204, 210, 212, 216, 226, 228, 232, 240]

def bank : List (ℕ × ℕ × ℕ) := [
  (1,0,0),
  (4,64,64),
  (2,128,128),
  (34,24,0),
  (36,16,16),
  (10,4,4),
  (18,8,8),
  (4,64,160),
  (64,48,48),
  (10,32,32),
  (4,160,64),
  (40,152,128),
  (18,16,128),
  (20,136,136),
  (8,96,200),
  (2,96,128),
  (12,132,132),
  (20,144,192),
  (6,128,64),
  (16,80,208)]

set_option maxHeartbeats 3000000 in
private theorem cover : coverBits labels bank =
    2^(labels.length*(labels.length*labels.length))-1 := by decide +kernel

theorem dispatch {X Y Z : Fin 8 → Prop}
    (hX : ∃ x ∈ labels, Contains X x) (hY : ∃ y ∈ labels, Contains Y y)
    (hZ : ∃ z ∈ labels, Contains Z z) :
    ∃ s ∈ bank, Uses s X Y Z ∨ Uses s Y Z X ∨ Uses s Z X Y :=
  mask_dispatch cover hX hY hZ

end TongWorld.ArithmeticCuts.TriCut.Four
