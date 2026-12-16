import TongWorld.TailOrders
import TongWorld.MixedLower
import TongWorld.EvenDetect

/-! # Choosing a pair of low modes for asymmetric ranks on nineteen labels -/

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen

variable {K : Type*} [Field K] {A B : Table 19 K} {a b r t : ℕ}

def Upper (A : Table 19 K) : Prop :=
  Above (orders A) 9 ∧ Above (orders (turn A)) 9 ∧ Above (orders (turn (turn A))) 9

def Small (r : ℕ) (A : Table 19 K) : Prop :=
  (flat A).rank ≤ r ∧ (flat (turn A)).rank ≤ r ∧ (flat (turn (turn A))).rank ≤ r

def Seen (t : ℕ) (A : Table 19 K) : Prop :=
  EitherDetected t A ∨ EitherDetected t (turn A) ∨ EitherDetected t (turn (turn A))

def CoveredSide (a b : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ {A B : Table 19 K}, Splits A B → LowPair 10 A → Small a A → Small b B →
    Seen (a+1) A ∨ Seen (b+1) B

theorem Upper.next (h : Upper A) : Upper (turn A) := ⟨h.2.1,h.2.2,h.1⟩

theorem Upper.back (h : Upper (turn A)) : Upper A := ⟨h.2.2,h.1,h.2.1⟩

theorem Small.next (h : Small r A) : Small r (turn A) := ⟨h.2.1,h.2.2,h.1⟩

theorem Small.back (h : Small r (turn A)) : Small r A := ⟨h.2.2,h.1,h.2.1⟩

theorem Seen.back (h : Seen t (turn A)) : Seen t A := by
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl h

theorem Seen.next (h : Seen t A) : Seen t (turn A) :=
  Seen.back (A:=turn A) (Seen.back (A:=turn (turn A)) h)

theorem cross_value (h : Splits A B) {i j : Fin 19} (hi : orders A i)
    (hj : orders (turn B) j) : 19 ≤ i.val+j.val := by
  obtain ⟨x,hx,hx',hx''⟩ := hi
  obtain ⟨y,hy,hy',hy''⟩ := hj
  have hu : AxesPivot A i.val :=
    ⟨x,⟨⟨i,rfl,hx'⟩,hx''⟩,fun a b => congrFun hx (a,b)⟩
  have hv : AxesPivot (turn B) j.val :=
    ⟨y,⟨⟨j,rfl,hy'⟩,hy''⟩,fun a b => congrFun hy (a,b)⟩
  exact axes_cross (fun a b c => by unfold turn; rw [h]; exact if_congr (by omega) rfl rfl)
    hu hv.swap

theorem crossed (h : Splits A B) (ha : LowAt 10 A) :
    Above (orders (turn B)) 9 := by
  obtain ⟨i,hi,hp⟩ := ha
  intro j hj
  have := cross_value h hp hj
  omega

theorem reversed (h : Splits A B) (hb : LowAt 10 (turn B)) :
    Above (orders A) 9 := by
  obtain ⟨j,hj,hp⟩ := hb
  intro i hi
  have := cross_value h hi hp
  omega

theorem upper_across (h : Splits A B) (hl : LowPair 10 A) : Upper B :=
  ⟨reversed h.flip hl.2,crossed h hl.1,crossed h.turn hl.2⟩

/-- A high third mode forces a low third mode in the other summand. -/
theorem upper_same (h : Splits A B) (hab : a+b ≤ 29) (ha : Small a A) (hb : Small b B)
    (hz : ¬LowAt 10 (turn (turn A))) : Upper A := by
  have hh := (split_low (c:=10) h.turn.turn (by decide) hab ha.2.2 hb.2.2).resolve_left hz
  exact ⟨crossed h.flip.turn.turn hh,reversed h.turn hh,
    fun i hi => le_of_not_gt fun he => hz ⟨i,by omega,hi⟩⟩

theorem on_three (c : CoveredSide a b K) (h : Splits A B) (ha : Small a A) (hb : Small b B)
    (hl : LowPair 10 A ∨ LowPair 10 (turn A) ∨ LowPair 10 (turn (turn A))) :
    Seen (a+1) A ∨ Seen (b+1) B := by
  rcases hl with h₁|h₂|h₃
  · exact c h h₁ ha hb
  · exact (c h.turn h₂ ha.next hb.next).imp Seen.back Seen.back
  · exact (c h.turn.turn h₃ ha.next.next hb.next.next).imp Seen.next Seen.next

theorem detect_sixteen (c : CoveredSide 14 15 K) (c' : CoveredSide 15 14 K)
    (h : Splits A B) (ha : Small 14 A) (hb : Small 15 B) : Seen 15 A ∨ Seen 16 B := by
  rcases split_pair (c:=10) h (by decide) (by decide) ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2
    with hl|hl
  · exact on_three c h ha hb hl
  exact (on_three c' h.flip hb ha hl).symm

end TongWorld.ArithmeticCuts.TriCut.Nineteen
