import TongWorld.ElevenProfile
import TongWorld.ElevenPairs
import TongWorld.ElevenTriples
import TongWorld.ElevenQuads

/-! # Passing from leading positions to the eleven-label certificates -/

namespace TongWorld.ArithmeticCuts.TriCut

variable {K : Type*} [Field K] {A B : Table 11 K}

set_option maxHeartbeats 3000000 in
private theorem low_pairs : ∀ a : Fin 11, a.val ≤ 5 →
    ∀ b : Fin 11, a < b →
    ∃ x ∈ ElevenPairs.labels, ∀ i : Fin 11, x.testBit i.val = true → i=a ∨ i=b := by
  decide +kernel

private theorem two_marks (ha : (flat A).rank ≤ 9) (h : ElevenLow A) :
    ∃ x ∈ ElevenPairs.labels, Contains (orders A) x := by
  obtain ⟨e,hl,hp⟩ := eleven_marks (k:=2) (by omega : (flat A).rank + 2 ≤ 11) h
  obtain ⟨x,hx,hx'⟩ := low_pairs (e 0) hl (e 1) (e.strictMono (by decide))
  refine ⟨x,hx,fun i hi => ?_⟩
  rcases hx' i hi with rfl|rfl
  · exact hp 0
  · exact hp 1

set_option maxHeartbeats 3000000 in
private theorem low_triples : ∀ a : Fin 11, a.val ≤ 5 →
    ∀ b : Fin 11, a < b → ∀ c : Fin 11, b < c →
    ∃ x ∈ ElevenTriples.labels, ∀ i : Fin 11, x.testBit i.val = true → i=a ∨ i=b ∨ i=c := by
  decide +kernel

private theorem three_marks (ha : (flat A).rank ≤ 8) (h : ElevenLow A) :
    ∃ x ∈ ElevenTriples.labels, Contains (orders A) x := by
  obtain ⟨e,hl,hp⟩ := eleven_marks (k:=3) (by omega : (flat A).rank + 3 ≤ 11) h
  obtain ⟨x,hx,hx'⟩ := low_triples (e 0) hl (e 1) (e.strictMono (by decide))
    (e 2) (e.strictMono (by decide))
  refine ⟨x,hx,fun i hi => ?_⟩
  rcases hx' i hi with rfl|rfl|rfl
  · exact hp 0
  · exact hp 1
  · exact hp 2

set_option maxHeartbeats 3000000 in
private theorem low_quads : ∀ a : Fin 11, a.val ≤ 5 →
    ∀ b : Fin 11, a < b → ∀ c : Fin 11, b < c → ∀ d : Fin 11, c < d →
    ∃ x ∈ ElevenQuads.labels, ∀ i : Fin 11, x.testBit i.val = true → i=a ∨ i=b ∨ i=c ∨ i=d := by
  decide +kernel

private theorem four_marks (ha : (flat A).rank ≤ 7) (h : ElevenLow A) :
    ∃ x ∈ ElevenQuads.labels, Contains (orders A) x := by
  obtain ⟨e,hl,hp⟩ := eleven_marks (k:=4) (by omega : (flat A).rank + 4 ≤ 11) h
  obtain ⟨x,hx,hx'⟩ := low_quads (e 0) hl (e 1) (e.strictMono (by decide))
    (e 2) (e.strictMono (by decide)) (e 3) (e.strictMono (by decide))
  refine ⟨x,hx,fun i hi => ?_⟩
  rcases hx' i hi with rfl|rfl|rfl|rfl
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hp 3

/-- Detect a minor in one cyclic ordering. -/
def ElevenMinor (s : ℕ) (A : Table 11 K) : Prop :=
  Detected s A ∨ Detected s (turn A) ∨ Detected s (turn (turn A))

private theorem test_low {r s : ℕ} {labels : List ℕ} {bank : List (ℕ × ℕ × ℕ)}
    (hc : RowsCover labels bank)
    (hm : ∀ {m}, m ∈ bank → MinorCert 11 s m)
    (pick : ∀ {T : Table 11 K}, (flat T).rank ≤ r → ElevenLow T →
      ∃ x ∈ labels, Contains (orders T) x)
    (h : Splits A B) (hlo : ElevenLowModes A)
    (ha : (flat A).rank ≤ r) (ha' : (flat (turn A)).rank ≤ r)
    (ha'' : (flat (turn (turn A))).rank ≤ r) : ElevenMinor s B := by
  obtain ⟨m,hb,hu|hu|hu⟩ := row_dispatch hc
    (pick ha hlo.1) (pick ha' hlo.2.1) (pick ha'' hlo.2.2)
  · exact .inl (chain_detect h (hm hb) hu)
  · exact .inr (.inl (chain_detect h.turn (hm hb) hu))
  · exact .inr (.inr (chain_detect h.turn.turn (hm hb) hu))

/-- Mode ranks seven and nine force a minor of order sixteen on the
first side or one of order twenty on the second. -/
theorem eleven_seven_detect (h : Splits A B)
    (ha : (flat A).rank ≤ 7) (hb : (flat B).rank ≤ 9)
    (ha' : (flat (turn A)).rank ≤ 7) (hb' : (flat (turn B)).rank ≤ 9)
    (ha'' : (flat (turn (turn A))).rank ≤ 7) (hb'' : (flat (turn (turn B))).rank ≤ 9) :
    ElevenMinor 8 A ∨ ElevenMinor 10 B := by
  rcases eleven_profile h (by decide : 7+9 ≤ 16) ha hb ha' hb' ha'' hb'' with hx|hx
  · exact .inr (test_low ElevenQuads.coverage ElevenQuads.verified four_marks h hx ha ha' ha'')
  · exact .inl (test_low ElevenPairs.coverage ElevenPairs.verified two_marks h.flip hx hb hb' hb'')

/-- At mode rank eight on both sides the same test applies in both directions. -/
theorem eleven_eight_detect (h : Splits A B)
    (ha : (flat A).rank ≤ 8) (hb : (flat B).rank ≤ 8)
    (ha' : (flat (turn A)).rank ≤ 8) (hb' : (flat (turn B)).rank ≤ 8)
    (ha'' : (flat (turn (turn A))).rank ≤ 8) (hb'' : (flat (turn (turn B))).rank ≤ 8) :
    ElevenMinor 9 A ∨ ElevenMinor 9 B := by
  rcases eleven_profile h (by decide : 8+8 ≤ 16) ha hb ha' hb' ha'' hb'' with hx|hx
  · exact .inr (test_low ElevenTriples.coverage ElevenTriples.verified three_marks h hx ha ha' ha'')
  · exact .inl (test_low ElevenTriples.coverage ElevenTriples.verified three_marks h.flip hx hb hb' hb'')

end TongWorld.ArithmeticCuts.TriCut
