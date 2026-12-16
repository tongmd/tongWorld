import TongWorld.SwitchBits
import TongWorld.SwitchWalk

/-! # Failure on a given source forces an increase of priority -/

namespace TongWorld.ArithmeticCuts.Pencil.Duo
open Finset
open private fresh_count from TongWorld.DuoMatch

variable {m u q t n x y z k w : ℕ} {p : Ladder} {L D : Finset ℕ}

private def Pending (L D : Finset ℕ) (z : ℕ) : Prop :=
  ∀ i, i ∈ L ↔ z.testBit i = true ∨ i ∈ D

private theorem remove_one (h : Pending L D z) {a : ℕ} (ha : a ∈ D) :
    Pending L (D.erase a) (z ||| 2^a) := by
  intro i
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,mem_erase]
  by_cases he : a = i
  · subst i; simp [(h a),ha]
  · simp [h i,he,Ne.symm he]

private theorem final_word (hl : L ⊆ range m)
    (he : ∀ i, x.testBit i = true ↔ i < m ∧ i ∉ L)
    (hp : Pending L ∅ z) : x = (2^m-1) ^^^ z := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hz : i ∈ L ↔ z.testBit i = true := by simpa using hp i
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  by_cases h : i ∈ L
  · simp [(hz.mp h),mem_range.mp (hl h),Bool.eq_false_iff.mpr (mt (he i).mp (by simp [h]))]
  · have ha := Bool.eq_false_iff.mpr (mt hz.mpr h)
    by_cases hi : i < m
    · simp [ha,hi,(he i).mpr ⟨hi,h⟩]
    · simp [ha,hi,Bool.eq_false_iff.mpr (mt (he i).mp (by simp [hi]))]

private theorem end_branch (hl : L ⊆ range m)
    (he : ∀ i, x.testBit i = true ↔ i < m ∧ i ∉ L)
    (hx : x.testBit 0 = true) (hp : Pending L D z)
    (hd : D.card = k) (hf : finishLevel p m y k z = true)
    (fresh : ∀ a ∈ D, z.testBit a = false) :
    level p x < level p y := by
  rw [finishLevel] at hf
  split at hf
  · have hD : D = ∅ := card_eq_zero.mp (by omega)
    subst D
    rw [final_word hl he hp]
    exact of_decide_eq_true hf
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hf
  obtain ⟨hk,hf⟩ := hf
  have hd0 : D ≠ ∅ := by intro h; simp [h,hk] at hd
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hd0
  have haL := (hp a).mpr (.inr ha)
  have hne : a ≠ 0 := by rintro rfl; exact ((he 0).mp hx).2 haL
  have hh := hf a (List.mem_range.mpr (mem_range.mp (hl haL)))
  have hem : D.erase a = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem ha]; omega)
  have hh' := remove_one hp ha
  rw [hem] at hh'
  rw [final_word hl he hh']
  simpa [hne,fresh a ha] using hh

private theorem exclude_sound (hl : L ⊆ range m)
    (he : ∀ i, x.testBit i = true ↔ i < m ∧ i ∉ L)
    (hx : x.testBit 0 = true)
    (hs : ∀ a, 0 < a → a < m → alone m u y a false = true → a ∈ L)
    (ht : ∀ a b c r, 0 < a → a < b → b < m → paired m u y a b c r = true → a ∈ L ∨ b ∈ L)
    (hc : excludeTree p m u y k z w = true)
    (hp : Pending L D z) (hd : D.card+1 = k)
    (fresh : ∀ a ∈ D, z.testBit a = false) :
    level p x < level p y := by
  induction k generalizing D z w with
  | zero => omega
  | succ k ih =>
    have step {a w' : ℕ} (ha : a ∈ L) (hz : z.testBit a = false)
        (h : excludeTree p m u y k (z ||| 2^a) w' = true) : level p x < level p y := by
      have hD := (hp a).mp ha
      simp only [hz,Bool.false_eq_true,false_or] at hD
      refine ih h (remove_one hp hD) ?_ ?_
      · have := card_pos.mpr (show D.Nonempty from ⟨a,hD⟩)
        rw [card_erase_of_mem hD]; omega
      intro i hi
      obtain ⟨hne,hd⟩ := mem_erase.mp hi
      simp [Nat.testBit_two_pow,Ne.symm hne,fresh i hd]
    rw [excludeTree] at hc
    split at hc
    · exact end_branch hl he hx hp (by omega) hc fresh
    split at hc
    · simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨ha,hab⟩,hb⟩,hza⟩,hzb⟩,h⟩,h₁⟩,h₂⟩ := hc
      rcases ht _ _ _ _ ha hab hb h with h|h
      · exact step h hza h₁
      · exact step h hzb h₂
    · rename_i hne
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hc
      obtain ⟨⟨⟨ha,hz⟩,h⟩,h'⟩ := hc
      exact step (hs _ (Nat.pos_of_ne_zero hne) ha h) hz h'

theorem plain_options {X Y : Fin n → Prop}
    (hn : n = t+m) (hu : u ≤ m)
    (hx : Encoded m q x) (hy : Encoded m q y) (h₀ : x.testBit 0 = true)
    (hX : Marks X t x) (hY : Marks Y t y) (hle : level p y ≤ level p x)
    (hc : Checked (baseCheck p m u q) m q 0) :
    HighOptions X Y t u := by
  obtain ⟨L,hL,hq,he⟩ := hx
  obtain ⟨full,v,r,hc,hv,hfull⟩ := walk_ok hy hc
  have mark : Marks (fun i => t ≤ i.val ∧ Y i) t v := by
    intro j i hi hh
    exact ⟨by omega,hY j i hi (hv i hh)⟩
  have hit (a : ℕ) (ha : a < m) (h : a ∉ L) : X ⟨t+a,by omega⟩ :=
    hX _ _ rfl ((he a).mpr ⟨ha,h⟩)
  by_contra bad
  have one (a : ℕ) (ha : 0 < a) (hb : a < m) (h : alone m u v a false = true) : a ∈ L := by
    by_contra hno
    apply bad
    refine .inl ⟨⟨t+a,by omega⟩,hit a hb hno,by simp; omega,?_⟩
    simp only [alone,Bool.false_and,Bool.or_false] at h
    simpa only [Nat.add_sub_cancel_left] using single_ok hn le_rfl mark h hu
  have two (a b c r : ℕ) (ha : 0 < a) (hab : a < b) (hb : b < m)
      (h : paired m u v a b c r = true) : a ∈ L ∨ b ∈ L := by
    by_contra! hno
    apply bad
    refine .inr ⟨⟨t+a,by omega⟩,⟨t+b,by omega⟩,hit a (by omega) hno.1,hit b hb hno.2,
      by simp; omega,by simp; omega,?_⟩
    simpa only [Nat.add_sub_cancel_left] using pair_ok hn le_rfl mark hu hab h
  unfold baseCheck at hc
  split at hc
  · have := fresh_count L one two hc L (fun _ h _ => h)
    omega
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hf,h⟩ := hc
  have ha := exclude_sound hL he h₀ one two h
    (show Pending L L 0 by intro i; simp) (by omega) (by simp)
  exact (not_lt.mpr hle) (hfull hf ▸ ha)

end TongWorld.ArithmeticCuts.Pencil.Duo
