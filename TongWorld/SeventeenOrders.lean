import TongWorld.TailOrders
import TongWorld.SeventeenLabels414
import TongWorld.EvenDetect

/-! # Choosing four pivots on the last nine positions -/

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen
open Q414
variable {K : Type*} [Field K] {A B : Table 17 K}

def Picks (A : Table 17 K) (l : List ℕ) : Prop :=
  ∃ x ∈ l, Contains (orders A) x

private def fourCode (a b c d : Fin 17) :=
  2^a.val ||| 2^b.val ||| 2^c.val ||| 2^d.val

set_option synthInstance.maxSize 5000 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 8000000 in
private theorem ordered : ∀ a : Fin 17, 8 ≤ a.val →
    ∀ b : Fin 17, a < b → ∀ c : Fin 17, b < c → ∀ d : Fin 17, c < d →
    let x := fourCode a b c d
    x ∈ high ∧ (a.val ≤ 9 → x ∈ early) ∧ (c.val < 13 → x ∈ slim) ∧
      (c.val < 13 → d.val < 14 → x ∈ short) := by
  decide +kernel

theorem upper_pick (hr : (flat A).rank ≤ 13) (ha : Above (orders A) 8) :
    Picks A high ∧ (LowAt 9 A → Picks A early) ∧
    (tailDim A 13 ≤ 1 → Picks A slim ∧ (tailDim A 14 = 0 → Picks A short)) := by
  have h₄ : (flat A).rank + 4 ≤ 17 := by omega
  obtain ⟨e,h₁,h₂,h₃,h₄'⟩ : ∃ e : Fin 4 ↪o Fin 17,
      (LowAt 9 A → (e 0).val ≤ 9) ∧ orders A (e 0) ∧ orders A (e 1) ∧
      orders A (e 2) ∧ orders A (e 3) := by
    by_cases h : LowAt 9 A
    · obtain ⟨e,he,hp⟩ := odd_marks h₄ h
      exact ⟨e,fun _ => he,hp _,hp _,hp _,hp _⟩
    obtain ⟨e,_,_,_,hp⟩ := high_marks h₄ ha
    exact ⟨e,fun hh => (h hh).elim,hp _,hp _,hp _,hp _⟩
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  let x := fourCode (e 0) (e 1) (e 2) (e 3)
  obtain ⟨hx,he,hs,hz⟩ := ordered (e 0) (ha _ h₂)
    (e 1) (e.strictMono (by decide)) (e 2) (e.strictMono (by decide)) (e 3) h23
  have hmem : Contains (orders A) x := by
    intro i hi
    simp only [x,fourCode,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,Fin.val_inj] at hi
    rcases hi with ((rfl|rfl)|rfl)|rfl
    · exact h₂
    · exact h₃
    · exact h₄'.1
    · exact h₄'.2
  refine ⟨⟨x,hx,hmem⟩,fun h => ⟨x,he (h₁ h),hmem⟩,fun h => ?_⟩
  have hc : (e 2).val < 13 := by
    apply lt_of_not_ge
    intro hn
    have hh := tailDim_pivot h₄'.1 hn (Fin.lt_def.mp h23)
    have hh' := tailDim_pivot h₄'.2 le_rfl (e 3).isLt
    omega
  refine ⟨⟨x,hs hc,hmem⟩,fun ht => ⟨x,hz hc ?_,hmem⟩⟩
  apply lt_of_not_ge
  intro hn
  have hh := tailDim_pivot h₄'.2 hn (e 3).isLt
  omega

private theorem cross_value (h : Splits A B) {i j : Fin 17} (hi : orders A i)
    (hj : orders (turn B) j) : 17 ≤ i.val+j.val := by
  obtain ⟨x,hx,hx',hx''⟩ := hi
  obtain ⟨y,hy,hy',hy''⟩ := hj
  have hu : AxesPivot A i.val :=
    ⟨x,⟨⟨i,rfl,hx'⟩,hx''⟩,fun a b => congrFun hx (a,b)⟩
  have hv : AxesPivot (turn B) j.val :=
    ⟨y,⟨⟨j,rfl,hy'⟩,hy''⟩,fun a b => congrFun hy (a,b)⟩
  exact axes_cross (fun a b c => by unfold turn; rw [h]; exact if_congr (by omega) rfl rfl)
    hu hv.swap

private theorem crossed (h : Splits A B) (ha : LowAt 9 A) :
    Above (orders (turn B)) 8 := by
  obtain ⟨i,hi,hp⟩ := ha
  intro j hj
  have := cross_value h hp hj
  omega

private theorem reversed (h : Splits A B) (hb : LowAt 9 (turn B)) :
    Above (orders A) 8 := by
  obtain ⟨j,hj,hp⟩ := hb
  intro i hi
  have := cross_value h hi hp
  omega

def Upper (A : Table 17 K) : Prop :=
  Above (orders A) 8 ∧ Above (orders (turn A)) 8 ∧ Above (orders (turn (turn A))) 8

theorem upper_across (h : Splits A B) (hl : LowPair 9 A) : Upper B :=
  ⟨reversed h.flip hl.2,crossed h hl.1,crossed h.turn hl.2⟩

/-- If the third mode has no pivot through nine, the opposite
side has one there. This forces the first two modes above seven. -/
theorem upper_same (h : Splits A B) (ha : (flat (turn (turn A))).rank ≤ 13)
    (hb : (flat (turn (turn B))).rank ≤ 13) (hz : ¬LowAt 9 (turn (turn A))) : Upper A := by
  have hh := (split_low (c:=9) h.turn.turn (by decide) (by decide) ha hb).resolve_left hz
  exact ⟨crossed h.flip.turn.turn hh,reversed h.turn hh,
    fun i hi => le_of_not_gt fun he => hz ⟨i,by omega,hi⟩⟩

end TongWorld.ArithmeticCuts.TriCut.Seventeen
