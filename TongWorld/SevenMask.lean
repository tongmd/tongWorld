import TongWorld.TriMask

/-! # A finite covering argument for the seventh coefficient at ranks four and five -/

namespace TongWorld.ArithmeticCuts.TriCut.Seven
/- Each mask is either the zero coordinate or two of the other six. -/

def labels : List ℕ := [1,6,10,12,18,20,24,34,36,40,48,66,68,72,80,96]

/-- The exceptional mask registers a common last coordinate in two
input kernels. All remaining masks give triangular minor certificates. -/
def paired : ℕ × ℕ × ℕ := (64,64,0)

def bank : List (ℕ × ℕ × ℕ) := [paired,
  (1,0,0),
  (2,0,0),
  (4,0,32),
  (8,16,16),
  (4,32,0),
  (4,64,64),
  (8,16,32),
  (8,32,16),
  (8,32,72),
  (12,4,64),
  (68,16,16),
  (0,48,48),
  (8,72,16),
  (8,32,40),
  (12,4,4),
  (32,80,80),
  (16,20,20),
  (8,68,68),
  (12,16,64),
  (16,12,12),
  (8,72,72),
  (16,80,80),
  (32,48,80),
  (16,12,68),
  (8,68,72),
  (8,72,68),
  (32,80,48)]

set_option maxHeartbeats 3000000 in
private theorem cover : coverBits labels bank =
    2^(labels.length*(labels.length*labels.length))-1 := by decide +kernel

theorem dispatch {X Y Z : Fin 7 → Prop}
    (hX : ∃ x ∈ labels, Contains X x) (hY : ∃ y ∈ labels, Contains Y y)
    (hZ : ∃ z ∈ labels, Contains Z z) :
    ∃ s ∈ bank, Uses s X Y Z ∨ Uses s Y Z X ∨ Uses s Z X Y :=
  mask_dispatch cover hX hY hZ

end TongWorld.ArithmeticCuts.TriCut.Seven
