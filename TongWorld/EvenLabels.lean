import TongWorld.EvenDetect
import TongWorld.SixteenHighLabels

/-! # The upper half of the sixteen positions -/

namespace TongWorld.ArithmeticCuts.TriCut

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 200000

namespace Q312

set_option maxHeartbeats 3000000 in
private theorem ordered : ∀ a : Fin 16, 8 ≤ a.val →
    ∀ b : Fin 16, a < b →
    ∀ c : Fin 16, b < c →
    ∃ x ∈ all, (a.val = 8 → x ∈ mid) ∧ (c.val+1 < 16 → x ∈ omitLast) ∧
      (a.val = 8 → c.val+1 < 16 → x ∈ both) ∧
      ∀ i : Fin 16, x.testBit i.val = true → i=a ∨ i=b ∨ i=c := by
  decide +kernel

theorem pick {K : Type*} [Field K] {A : Table 16 K} (hr : (flat A).rank ≤ 13)
    (ha : Above (orders A) 8) : HighLabel 8 all mid omitLast both A := by
  obtain ⟨e,he,hm,ht,hp⟩ := high_marks (k:=3) (by omega : (flat A).rank + 3 ≤ 16) ha
  obtain ⟨x,hx,h₁,h₂,h₃,hu⟩ := ordered (e 0) he
    (e 1) (e.strictMono (by decide))
    (e 2) (e.strictMono (by decide))
  refine ⟨x,?_,hx,fun h => h₁ (hm h),fun h => h₂ (ht h 2),
    fun h h' => h₃ (hm h) (ht h' 2)⟩
  intro i hi
  rcases hu i hi with rfl|rfl|rfl
  · exact hp 0
  · exact hp 1
  · exact hp 2

end Q312

namespace Q413

set_option maxHeartbeats 3000000 in
private theorem ordered : ∀ a : Fin 16, 8 ≤ a.val →
    ∀ b : Fin 16, a < b →
    ∀ c : Fin 16, b < c →
    ∀ d : Fin 16, c < d →
    ∃ x ∈ all, (a.val = 8 → x ∈ mid) ∧ (d.val+1 < 16 → x ∈ omitLast) ∧
      (a.val = 8 → d.val+1 < 16 → x ∈ both) ∧
      ∀ i : Fin 16, x.testBit i.val = true → i=a ∨ i=b ∨ i=c ∨ i=d := by
  decide +kernel

theorem pick {K : Type*} [Field K] {A : Table 16 K} (hr : (flat A).rank ≤ 12)
    (ha : Above (orders A) 8) : HighLabel 8 all mid omitLast both A := by
  obtain ⟨e,he,hm,ht,hp⟩ := high_marks (k:=4) (by omega : (flat A).rank + 4 ≤ 16) ha
  obtain ⟨x,hx,h₁,h₂,h₃,hu⟩ := ordered (e 0) he
    (e 1) (e.strictMono (by decide))
    (e 2) (e.strictMono (by decide))
    (e 3) (e.strictMono (by decide))
  refine ⟨x,?_,hx,fun h => h₁ (hm h),fun h => h₂ (ht h 3),
    fun h h' => h₃ (hm h) (ht h' 3)⟩
  intro i hi
  rcases hu i hi with rfl|rfl|rfl|rfl
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hp 3

end Q413

namespace Q514

set_option maxHeartbeats 3000000 in
private theorem ordered : ∀ a : Fin 16, 8 ≤ a.val →
    ∀ b : Fin 16, a < b →
    ∀ c : Fin 16, b < c →
    ∀ d : Fin 16, c < d →
    ∀ e : Fin 16, d < e →
    ∃ x ∈ all, (a.val = 8 → x ∈ mid) ∧ (e.val+1 < 16 → x ∈ omitLast) ∧
      (a.val = 8 → e.val+1 < 16 → x ∈ both) ∧
      ∀ i : Fin 16, x.testBit i.val = true → i=a ∨ i=b ∨ i=c ∨ i=d ∨ i=e := by
  decide +kernel

theorem pick {K : Type*} [Field K] {A : Table 16 K} (hr : (flat A).rank ≤ 11)
    (ha : Above (orders A) 8) : HighLabel 8 all mid omitLast both A := by
  obtain ⟨e,he,hm,ht,hp⟩ := high_marks (k:=5) (by omega : (flat A).rank + 5 ≤ 16) ha
  obtain ⟨x,hx,h₁,h₂,h₃,hu⟩ := ordered (e 0) he
    (e 1) (e.strictMono (by decide))
    (e 2) (e.strictMono (by decide))
    (e 3) (e.strictMono (by decide))
    (e 4) (e.strictMono (by decide))
  refine ⟨x,?_,hx,fun h => h₁ (hm h),fun h => h₂ (ht h 4),
    fun h h' => h₃ (hm h) (ht h' 4)⟩
  intro i hi
  rcases hu i hi with rfl|rfl|rfl|rfl|rfl
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hp 3
  · exact hp 4

end Q514

end TongWorld.ArithmeticCuts.TriCut
