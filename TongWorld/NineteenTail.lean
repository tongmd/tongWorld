import TongWorld.NineteenDispatch

/-! # Switching the two rank budgets on a common final interval -/

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen

variable {K : Type*} [Field K] {A B : Table 19 K} {a b : ℕ}

abbrev Label := ℕ × ℕ × ℕ

/-- Each kernel has vectors supported on the final interval spanning
a subspace of codimension at most one in that interval. -/
def Corner (a : ℕ) (A : Table 19 K) : Prop :=
  18-a ≤ tailDim A a ∧ 18-a ≤ tailDim (turn A) a ∧ 18-a ≤ tailDim (turn (turn A)) a

def UsesSome (bank : List Label) (A : Table 19 K) : Prop :=
  ∃ m ∈ bank, Uses m (orders A) (orders (turn A)) (orders (turn (turn A))) ∨
    Uses m (orders (turn A)) (orders (turn (turn A))) (orders A) ∨
    Uses m (orders (turn (turn A))) (orders A) (orders (turn A))

def Handles (a b : ℕ) (K : Type*) [Field K] (m : Label) : Prop :=
  ∀ {A B : Table 19 K}, Splits A B →
    Uses m (orders A) (orders (turn A)) (orders (turn (turn A))) →
    EitherDetected (b+1) B ∨ Corner a A

structure Checks (a b : ℕ) (bank : List Label) (K : Type*) [Field K] : Prop where
  handle : ∀ {m}, m ∈ bank → Handles a b K m
  low : ∀ {A : Table 19 K}, Small a A → LowModes 10 A → UsesSome bank A
  wide : ∀ {A : Table 19 K}, Small a A → Upper A → LowPair 10 A → UsesSome bank A
  slim : ∀ {A : Table 19 K}, Small a A → Upper A →
    tailDim A b ≤ 1 → tailDim (turn A) b ≤ 1 → tailDim (turn (turn A)) b ≤ 1 → UsesSome bank A

variable {bank other : List Label}

theorem Corner.next (h : Corner a A) : Corner a (turn A) := ⟨h.2.1,h.2.2,h.1⟩

theorem Corner.back (h : Corner a (turn A)) : Corner a A := ⟨h.2.2,h.1,h.2.1⟩

theorem Checks.corner (c : Checks a b bank K) (h : Splits A B) (hn : ¬ Seen (b+1) B)
    (hu : UsesSome bank A) : Corner a A := by
  obtain ⟨m,hm,h₁|h₂|h₃⟩ := hu
  · exact (c.handle hm h h₁).resolve_left (fun he => hn (.inl he))
  · exact ((c.handle hm h.turn h₂).resolve_left (fun he => hn (.inr (.inl he)))).back
  · exact ((c.handle hm h.turn.turn h₃).resolve_left (fun he => hn (.inr (.inr he)))).next

private theorem corner_bound (h : Splits A B) (ha : a ≤ 18) (hc : Corner a A) :
    tailDim B a ≤ 1 := by
  have := split_tail_dim (t:=a) h (by omega)
  have := hc.1
  omega

private theorem tail_le_fourteen (A : Table 19 K) (ha : 14 ≤ a) :
    tailDim A a ≤ tailDim A 14 := by
  unfold tailDim
  exact Submodule.finrank_mono (inf_le_inf_left _ (Pencil.tail_anti ha))

/-- A corner on the first side leaves at most one dimension in each
opposite kernel on the same interval. A second corner would force at least
seven dimensions in total on the final five coordinates. -/
theorem covered_side (c : Checks a b bank K) (d : Checks b a other K)
    (hab : (a=14 ∧ b=15) ∨ (a=15 ∧ b=14)) : CoveredSide a b K := by
  intro A B h hl ha hb
  by_cases hB : Seen (b+1) B
  · exact .inr hB
  left
  by_contra hA
  have ca : Corner a A := by
    apply c.corner h hB
    by_cases hz : LowAt 10 (turn (turn A))
    · exact c.low ha ⟨hl.1,hl.2,hz⟩
    exact c.wide ha (upper_same h (by omega) ha hb hz) hl
  have ha' : a ≤ 18 := by omega
  have cb := d.corner h.flip hA (d.slim hb (upper_across h hl)
    (corner_bound h ha' ca) (corner_bound h.turn ha' ca.next)
    (corner_bound h.turn.turn ha' ca.next.next))
  have h₁ := ca.1.trans (tail_le_fourteen A (by omega))
  have h₂ := cb.1.trans (tail_le_fourteen B (by omega))
  have h₃ := split_tail_dim (t:=14) h (by decide)
  omega

end TongWorld.ArithmeticCuts.TriCut.Nineteen
