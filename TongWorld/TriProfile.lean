import TongWorld.TriOrder
import TongWorld.TriArms

/-! # Selecting a triangular list from the three pairs of kernels -/

namespace TongWorld.ArithmeticCuts.TriCut

abbrev Cross (X Y : Fin 8 → Prop) := ∀ i j, X i → Y j → 8 ≤ i.val+j.val

variable {X Y Z A B C : Fin 8 → Prop}

private theorem low_four (h : OpenFour X A) (ha : Above A 4) : ¬ Above X 4 := by
  obtain ⟨i,hi,hne⟩ := h 4 ha ![4,5,6,7] (by decide)
  intro hx
  have := hx i hi
  have hh : i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 := ⟨hne 0,hne 1,hne 2,hne 3⟩
  omega

private theorem low_five (h : OpenFour X A) (ha : Above A 5) (hx : Above X 2)
    (b : Fin 8) : ∃ i, X i ∧ i ≠ b ∧ (i=2 ∨ i=3 ∨ i=4) := by
  have ht : ∀ a i : Fin 8, 5 ≤ i.val → ∃ j, i = ![a,5,6,7] j := by decide
  obtain ⟨i,hi,hne⟩ := h 5 ha _ (ht b)
  have := hx i hi
  have hh : i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 := ⟨hne 1,hne 2,hne 3⟩
  exact ⟨i,hi,hne 0,by omega⟩

private theorem both_five (h : OpenFour X A) (ha : Above A 5) (hx : Above X 3) :
    X 3 ∧ X 4 := by
  have hw : Above X 2 := fun i hi => le_trans (by decide : 2 ≤ 3) (hx i hi)
  obtain ⟨i,hi,hi',his⟩ := low_five h ha hw 3
  obtain ⟨j,hj,hj',hjs⟩ := low_five h ha hw 4
  have := hx i hi
  have h' := hx j hj
  rw [← show j = 3 by omega,← show i = 4 by omega]
  exact ⟨hj,hi⟩

private theorem six_tail (h : OpenFour X A) (ha : Above A 6) (hx : Above X 2) :
    (X 4 ∨ X 5) ∧ (X 2 ∨ X 5) := by
  obtain ⟨i,hi,hni⟩ := h 6 ha ![2,3,6,7] (by decide)
  obtain ⟨j,hj,hnj⟩ := h 6 ha ![3,4,6,7] (by decide)
  have h' := hx i hi
  have h'' := hx j hj
  have hi' : i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 6 ∧ i ≠ 7 := ⟨hni 0,hni 1,hni 2,hni 3⟩
  have hj' : j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 6 ∧ j ≠ 7 := ⟨hnj 0,hnj 1,hnj 2,hnj 3⟩
  have hir : i=4 ∨ i=5 := by omega
  have hjr : j=2 ∨ j=5 := by omega
  constructor
  · rcases hir with rfl|rfl
    · exact .inl hi
    · exact .inr hi
  · rcases hjr with rfl|rfl
    · exact .inl hj
    · exact .inr hj

private theorem above_first (h : Profile Y B) (hb : Cross X B) : Above X 2 := by
  obtain ⟨j,hj,hne⟩ := h.two ![7]
  have h7 : j ≠ 7 := hne 0
  intro i hi
  have := hb i j hi hj
  omega

private theorem above_second (h : Profile Y B) (hy : Cross Y A) : Above A 3 := by
  obtain ⟨j,hj,hne⟩ := h.three ![6,7]
  have h7 : j ≠ 6 ∧ j ≠ 7 := ⟨hne 0,hne 1⟩
  intro i hi
  have := hy j i hj hi
  omega

private theorem cross_lower {u v : ℕ} (hs : u+v=9)
    (ha : ¬ Above A u) (hc : Cross Y A) : Above Y v := by
  unfold Above at ha
  push_neg at ha
  obtain ⟨i,hi,hl⟩ := ha
  intro j hj
  have := hc j i hj hi
  omega

private theorem first_five (h₂ : Profile Y B) (h₃ : Profile Z C)
    (hXB : Cross X B) (hYA : Cross Y A) (hYC : Cross Y C) (hZA : Cross Z A) (hZB : Cross Z B)
    (ha : ¬ Above A 5) : Above X 5 ∧ Above Y 5 ∧ Above Z 5 := by
  have hb := low_four h₂.right (cross_lower (by decide : 5+4=9) ha hYA)
  have hc := low_four h₃.right (cross_lower (by decide : 5+4=9) ha hZA)
  exact ⟨cross_lower (by decide) hb hXB,cross_lower (by decide) hc hYC,
    cross_lower (by decide) hb hZB⟩

private theorem seven_four (h₂ : Profile Y B) (h₃ : Profile Z C)
    (hy : Above Y 2) (hz : Above Z 2) (hXB : Cross X B) (hXC : Cross X C)
    (hx : X 2 ∧ X 4) : Witness 7 X Y Z := by
  have hb : Above B 6 := by intro i hi; have := hXB 2 i hx.1 hi; omega
  have hc : Above C 6 := by intro i hi; have := hXC 2 i hx.1 hi; omega
  rcases (six_tail h₂.left hb hy).1 with h|h <;>
    rcases (six_tail h₃.left hc hz).1 with h'|h' <;>
    exact arm_two (by decide) hx h h'

private theorem seven_three (h₁ : Profile X A) (h₂ : Profile Y B) (h₃ : Profile Z C)
    (hx : Above X 2) (hy : Above Y 2) (hz : Above Z 2) (ha : Above A 5)
    (hXB : Cross X B) (hXC : Cross X C)
    (h₁' : ¬(X 2 ∧ X 4)) (h₂' : ¬(Y 2 ∧ Y 4)) (h₃' : ¬(Z 2 ∧ Z 4))
    (h : X 2) : Witness 7 X Y Z := by
  have hb : Above B 6 := by intro i hi; have := hXB 2 i h hi; omega
  have hc : Above C 6 := by intro i hi; have := hXC 2 i h hi; omega
  have hb' := six_tail h₂.left hb hy
  have hc' := six_tail h₃.left hc hz
  obtain ⟨i,hi,hne,hii⟩ := low_five h₁.left ha hx 2
  have h3 : X 3 := by
    rcases hii with rfl|rfl|rfl
    · exact (hne rfl).elim
    · exact hi
    · exact (h₁' ⟨h,hi⟩).elim
  have h5 {D : Fin 8 → Prop} (h : ¬(D 2 ∧ D 4)) (hd : (D 4 ∨ D 5) ∧ (D 2 ∨ D 5)) : D 5 := by
    by_contra hn
    exact h ⟨hd.2.resolve_right hn,hd.1.resolve_right hn⟩
  exact arm_two (b := 3) (by decide) ⟨h,h3⟩ (h5 h₂' hb') (h5 h₃' hc')

private theorem three_tail (h : Profile X A) (hx : Above X 2) (ha : Above A 5)
    (hn : ¬ X 2) : (X 3 ∧ X 4) ∧ ∃ i, 5 ≤ i.val ∧ X i := by
  have hx' : Above X 3 := by
    intro i hi
    have := hx i hi
    have hne : i ≠ 2 := fun he => hn (he ▸ hi)
    omega
  obtain ⟨i,hi,hne⟩ := h.three ![3,4]
  have h3 : i ≠ 3 ∧ i ≠ 4 := ⟨hne 0,hne 1⟩
  have := hx' i hi
  exact ⟨both_five h.left ha hx',i,by omega,hi⟩

/-- The leading orders select either a twelve-row obstruction on the
rank-five summand or a fourteen-row obstruction on its complement.
The first mode for the latter test may be chosen by cyclic permutation. -/
theorem select_witness (h₁ : Profile X A) (h₂ : Profile Y B) (h₃ : Profile Z C)
    (hXB : Cross X B) (hXC : Cross X C) (hYA : Cross Y A)
    (hYC : Cross Y C) (hZA : Cross Z A) (hZB : Cross Z B) :
    Witness 6 A B C ∨ Witness 7 X Y Z ∨ Witness 7 Y Z X ∨ Witness 7 Z X Y := by
  have ha := above_second h₂ hYA
  have hb := above_second h₃ hZB
  have hc := above_second h₁ hXC
  have ha' (h : Above X 5 ∧ Above Y 5 ∧ Above Z 5) : Witness 6 A B C :=
    arm_a (both_five h₁.right h.1 ha) (both_five h₂.right h.2.1 hb).2
      (both_five h₃.right h.2.2 hc).2
  by_cases a : Above A 5
  case neg => exact .inl (ha' (first_five h₂ h₃ hXB hYA hYC hZA hZB a))
  by_cases b : Above B 5
  case neg =>
    obtain ⟨y,z,x⟩ := first_five h₃ h₁ hYC hZB hZA hXB hXC b
    exact .inl (ha' ⟨x,y,z⟩)
  by_cases c : Above C 5
  case neg =>
    obtain ⟨z,x,y⟩ := first_five h₁ h₂ hZA hXC hXB hYC hYA c
    exact .inl (ha' ⟨x,y,z⟩)
  have hx := above_first h₂ hXB
  have hy := above_first h₃ hYC
  have hz := above_first h₁ hZA
  right
  by_cases x : X 2 ∧ X 4
  · exact .inl (seven_four h₂ h₃ hy hz hXB hXC x)
  by_cases y : Y 2 ∧ Y 4
  · exact .inr (.inl (seven_four h₃ h₁ hz hx hYC hYA y))
  by_cases z : Z 2 ∧ Z 4
  · exact .inr (.inr (seven_four h₁ h₂ hx hy hZA hZB z))
  by_cases x' : X 2
  · exact .inl (seven_three h₁ h₂ h₃ hx hy hz a hXB hXC x y z x')
  by_cases y' : Y 2
  · exact .inr (.inl (seven_three h₂ h₃ h₁ hy hz hx b hYC hYA y z x y'))
  by_cases z' : Z 2
  · exact .inr (.inr (seven_three h₃ h₁ h₂ hz hx hy c hZA hZB z x y z'))
  obtain ⟨h₁',_⟩ := three_tail h₁ hx a x'
  obtain ⟨h₂',i,hi,hi'⟩ := three_tail h₂ hy b y'
  obtain ⟨h₃',j,hj,hj'⟩ := three_tail h₃ hz c z'
  exact .inl (arm_three hi hj h₁' ⟨h₂'.2,hi'⟩ ⟨h₃'.2,hj'⟩)

end TongWorld.ArithmeticCuts.TriCut
