import TongWorld.TailOrders
import TongWorld.EvenDetect
import TongWorld.NineteenLabels

/-! # Selecting four or five pivots from the last ten positions -/

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen
variable {K : Type*} [Field K] {A : Table 19 K}

def Picks (A : Table 19 K) (l : List ℕ) : Prop :=
  ∃ x ∈ l, Contains (orders A) x

private def fourCode (a b c d : Fin 19) :=
  2^a.val ||| 2^b.val ||| 2^c.val ||| 2^d.val

private def fiveCode (a b c d f : Fin 19) :=
  fourCode a b c d ||| 2^f.val

section
set_option synthInstance.maxSize 12000
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 16000000

private theorem ordered_four : ∀ a : Fin 19, 9 ≤ a.val →
    ∀ b : Fin 19, a < b → ∀ c : Fin 19, b < c → ∀ d : Fin 19, c < d →
    let x := fourCode a b c d
    x ∈ Q415.high ∧ (a.val ≤ 10 → x ∈ Q415.early) ∧ (c.val < 14 → x ∈ Q415.slim) := by
  decide +kernel

private theorem ordered_five : ∀ a : Fin 19, 9 ≤ a.val →
    ∀ b : Fin 19, a < b → ∀ c : Fin 19, b < c → ∀ d : Fin 19, c < d →
    ∀ f : Fin 19, d < f →
    let x := fiveCode a b c d f
    x ∈ Q516.high ∧ (a.val ≤ 10 → x ∈ Q516.early) ∧ (d.val < 15 → x ∈ Q516.slim) := by
  decide +kernel
end

private theorem upper_marks {k : ℕ} [NeZero k] (hr : (flat A).rank + k ≤ 19)
    (ha : Above (orders A) 9) :
    ∃ e : Fin k ↪o Fin 19, (LowAt 10 A → (e 0).val ≤ 10) ∧ ∀ i, orders A (e i) := by
  by_cases h : LowAt 10 A
  · obtain ⟨e,he,hp⟩ := odd_marks hr h
    exact ⟨e,fun _ => he,hp⟩
  obtain ⟨e,_,_,_,hp⟩ := high_marks hr ha
  exact ⟨e,fun he => (h he).elim,hp⟩

/-- With at most one dimension in the tail the penultimate pivot precedes it. -/
private theorem penultimate {i j : Fin 19} {t : ℕ} (hi : orders A i) (hj : orders A j)
    (hij : i < j) (ht : tailDim A t ≤ 1) : i.val < t := by
  apply lt_of_not_ge
  intro hn
  have hh := tailDim_pivot hi hn (Fin.lt_def.mp hij)
  have hh' := tailDim_pivot hj le_rfl j.isLt
  omega

theorem upper_pick_four (hr : (flat A).rank ≤ 15) (ha : Above (orders A) 9) :
    Picks A Q415.high ∧ (LowAt 10 A → Picks A Q415.early) ∧
    (tailDim A 14 ≤ 1 → Picks A Q415.slim) := by
  obtain ⟨e,h₀,hp⟩ := upper_marks (k:=4) (by omega) ha
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  let x := fourCode (e 0) (e 1) (e 2) (e 3)
  obtain ⟨hx,he,hs⟩ := ordered_four (e 0) (ha _ (hp 0))
    (e 1) (e.strictMono (by decide)) (e 2) (e.strictMono (by decide)) (e 3) h23
  have hmem : Contains (orders A) x := by
    intro i hi
    simp only [x,fourCode,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,Fin.val_inj] at hi
    rcases hi with ((rfl|rfl)|rfl)|rfl <;> exact hp _
  exact ⟨⟨x,hx,hmem⟩,fun h => ⟨x,he (h₀ h),hmem⟩,
    fun h => ⟨x,hs (penultimate (hp 2) (hp 3) h23 h),hmem⟩⟩

theorem upper_pick_five (hr : (flat A).rank ≤ 14) (ha : Above (orders A) 9) :
    Picks A Q516.high ∧ (LowAt 10 A → Picks A Q516.early) ∧
    (tailDim A 15 ≤ 1 → Picks A Q516.slim) := by
  obtain ⟨e,h₀,hp⟩ := upper_marks (k:=5) (by omega) ha
  have h34 : e 3 < e 4 := e.strictMono (by decide)
  let x := fiveCode (e 0) (e 1) (e 2) (e 3) (e 4)
  obtain ⟨hx,he,hs⟩ := ordered_five (e 0) (ha _ (hp 0))
    (e 1) (e.strictMono (by decide)) (e 2) (e.strictMono (by decide))
    (e 3) (e.strictMono (by decide)) (e 4) h34
  have hmem : Contains (orders A) x := by
    intro i hi
    simp only [x,fiveCode,fourCode,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,Fin.val_inj] at hi
    rcases hi with (((rfl|rfl)|rfl)|rfl)|rfl <;> exact hp _
  exact ⟨⟨x,hx,hmem⟩,fun h => ⟨x,he (h₀ h),hmem⟩,
    fun h => ⟨x,hs (penultimate (hp 3) (hp 4) h34 h),hmem⟩⟩

end TongWorld.ArithmeticCuts.TriCut.Nineteen
