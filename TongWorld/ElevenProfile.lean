import TongWorld.OddProfile

/-! # The low leading position criterion specialized to eleven labels -/

namespace TongWorld.ArithmeticCuts.TriCut

variable {K : Type*} [Field K] {A B : Table 11 K}

def ElevenLow (A : Table 11 K) : Prop := LowAt 5 A

def ElevenLowModes (A : Table 11 K) : Prop := LowModes 5 A

/-- The dimensions of the disjoint kernels sum to at least six.
They cannot fit in the last five coordinates. Crossed contractions keep the low
pivots of different modes on the same side of the split. -/
theorem eleven_profile {a b : ℕ} (h : Splits A B) (hab : a+b ≤ 16)
    (ha : (flat A).rank ≤ a) (hb : (flat B).rank ≤ b)
    (ha' : (flat (turn A)).rank ≤ a) (hb' : (flat (turn B)).rank ≤ b)
    (ha'' : (flat (turn (turn A))).rank ≤ a) (hb'' : (flat (turn (turn B))).rank ≤ b) :
    ElevenLowModes A ∨ ElevenLowModes B :=
  odd_profile h (by decide : 11 = 2*5+1) hab ha hb ha' hb' ha'' hb''

/-- Take the first k leading positions in increasing order. -/
theorem eleven_marks {k : ℕ} [NeZero k] (ha : (flat A).rank + k ≤ 11) (h : ElevenLow A) :
    ∃ e : Fin k ↪o Fin 11, (e 0).val ≤ 5 ∧ ∀ i, orders A (e i) :=
  odd_marks (c:=5) ha h

end TongWorld.ArithmeticCuts.TriCut
