import TongWorld.SeventeenTail

/-! # Switching summands when the last coordinates are occupied -/

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen
open Q414

variable {K : Type*} [Field K] {A B : Table 17 K} {bank : List Label}

/-- Three rectangular checks and the rule for interpreting a record. -/
structure Checks (bank : List Label) (K : Type*) [Field K] : Prop where
  handle : ∀ {m}, m ∈ bank → Handles K m
  low : ∀ {A : Table 17 K}, LowModes 9 A →
    (flat A).rank ≤ 13 → (flat (turn A)).rank ≤ 13 → (flat (turn (turn A))).rank ≤ 13 →
    ∃ m ∈ bank, Uses m (orders A) (orders (turn A)) (orders (turn (turn A))) ∨
      Uses m (orders (turn A)) (orders (turn (turn A))) (orders A) ∨
      Uses m (orders (turn (turn A))) (orders A) (orders (turn A))
  highPair : RectRowsCover early early high bank
  narrow : RectRowsCover slim slim short bank

def Seen (T : Table 17 K) : Prop :=
  EitherDetected 14 T ∨ EitherDetected 14 (turn T) ∨ EitherDetected 14 (turn (turn T))

private theorem Seen.back (h : Seen (turn A)) : Seen A := by
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl h

private theorem Seen.next (h : Seen A) : Seen (turn A) :=
  Seen.back (A:=turn A) (Seen.back (A:=turn (turn A)) h)

private def Blocked (T : Table 17 K) : Prop :=
  Corner T ∨ Corner (turn T) ∨ Corner (turn (turn T))

private theorem use_record (c : Checks bank K) (h : Splits A B) (hn : ¬Seen B)
    (choose : ∃ m ∈ bank, Uses m (orders A) (orders (turn A)) (orders (turn (turn A))) ∨
      Uses m (orders (turn A)) (orders (turn (turn A))) (orders A) ∨
      Uses m (orders (turn (turn A))) (orders A) (orders (turn A))) : Blocked A := by
  obtain ⟨m,hm,hu|hu|hu⟩ := choose
  · exact .inl ((c.handle hm h hu).resolve_left (fun he => hn (.inl he)))
  · exact .inr (.inl ((c.handle hm h.turn hu).resolve_left (fun he => hn (.inr (.inl he)))))
  · exact .inr (.inr ((c.handle hm h.turn.turn hu).resolve_left (fun he => hn (.inr (.inr he)))))

def Small (T : Table 17 K) : Prop :=
  (flat T).rank ≤ 13 ∧ (flat (turn T)).rank ≤ 13 ∧ (flat (turn (turn T))).rank ≤ 13

private theorem Small.next (h : Small A) : Small (turn A) := ⟨h.2.1,h.2.2,h.1⟩

private theorem Upper.next (h : Upper A) : Upper (turn A) := ⟨h.2.1,h.2.2,h.1⟩

/-- Three final pivots in each kernel leave at most one in the opposite
kernel on the same interval. In the third mode all of the final three
coordinates are taken, so the opposite kernel admits the short list. -/
private theorem switch_side (c : Checks bank K) (h : Splits A B)
    (hb : Small B) (hu : Upper B) (hc : Corner A) : Seen A := by
  have h₁ := split_tail_dim (t:=13) h (by decide)
  have h₂ := split_tail_dim (t:=13) h.turn (by decide)
  have h₃ := split_tail_dim (t:=13) h.turn.turn (by decide)
  have h₄ := split_tail_dim (t:=14) h.turn.turn (by decide)
  obtain ⟨x,y,z,w⟩ := hc
  have hx : tailDim B 13 ≤ 1 := by omega
  have hy : tailDim (turn B) 13 ≤ 1 := by omega
  have hz : tailDim (turn (turn B)) 13 ≤ 1 := by omega
  have ht : tailDim (turn (turn B)) 14 = 0 := by omega
  have px := ((upper_pick hb.1 hu.1).2.2 hx).1
  have py := ((upper_pick hb.2.1 hu.2.1).2.2 hy).1
  have pz := ((upper_pick hb.2.2 hu.2.2).2.2 hz).2 ht
  by_contra hn
  rcases use_record c h.flip hn (rect_row_dispatch c.narrow px py pz) with ha|ha|ha
  · exact (by omega : ¬3 ≤ tailDim B 13) ha.1
  · exact (by omega : ¬3 ≤ tailDim (turn B) 13) ha.1
  · exact (by omega : ¬3 ≤ tailDim (turn (turn B)) 13) ha.1

private theorem on_pair (c : Checks bank K) (h : Splits A B) (ha : Small A) (hb : Small B)
    (hl : LowPair 9 A) : Seen A ∨ Seen B := by
  by_cases hs : Seen B
  · exact .inr hs
  left
  have hblock : Blocked A := by
    by_cases ht : LowAt 9 (turn (turn A))
    · exact use_record c h hs (c.low ⟨hl.1,hl.2,ht⟩ ha.1 ha.2.1 ha.2.2)
    obtain ⟨u,v,w⟩ := upper_same h ha.2.2 hb.2.2 ht
    exact use_record c h hs (rect_row_dispatch c.highPair
      ((upper_pick ha.1 u).2.1 hl.1) ((upper_pick ha.2.1 v).2.1 hl.2)
      (upper_pick ha.2.2 w).1)
  have hu := upper_across h hl
  rcases hblock with h₁|h₂|h₃
  · exact switch_side c h hb hu h₁
  · exact (switch_side c h.turn hb.next hu.next h₂).back
  · exact (switch_side c h.turn.turn hb.next.next hu.next.next h₃).back.back

private theorem on_three (c : Checks bank K) (h : Splits A B) (ha : Small A) (hb : Small B)
    (hl : LowPair 9 A ∨ LowPair 9 (turn A) ∨ LowPair 9 (turn (turn A))) :
    Seen A ∨ Seen B := by
  rcases hl with h₁|h₂|h₃
  · exact on_pair c h ha hb h₁
  · exact (on_pair c h.turn ha.next hb.next h₂).imp Seen.back Seen.back
  · exact (on_pair c h.turn.turn ha.next.next hb.next.next h₃).imp Seen.next Seen.next

theorem detect_fourteen (c : Checks bank K) (h : Splits A B) (ha : Small A) (hb : Small B) :
    Seen A ∨ Seen B := by
  rcases split_pair (c:=9) h (by decide) (by decide) ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2
    with hl|hl
  · exact on_three c h ha hb hl
  exact (on_three c h.flip hb ha hl).symm

end TongWorld.ArithmeticCuts.TriCut.Seventeen
