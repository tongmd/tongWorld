import TongWorld.OddProfile

/-! # The middle position at even order -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix Module

variable {n c a b : ℕ} [NeZero n] {K : Type*} [Field K] {A B : Table n K}

/-- At least one kernel has a pivot through c if their dimensions add
to more than the number of coordinates strictly above c. -/
theorem split_low (h : Splits A B) (hc : c < n) (hab : a+b ≤ n+c)
    (ha : (flat A).rank ≤ a) (hb : (flat B).rank ≤ b) : LowAt c A ∨ LowAt c B := by
  have hi : LinearMap.ker (flat A).vecMulLinear ⊓
      LinearMap.ker (flat B).vecMulLinear = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    funext i
    have he : ∑ j, x j * (A j i.rev 0 + B j i.rev 0) = 0 := by
      simp only [mul_add,Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) (congrFun hx.1 (i.rev,0)) (congrFun hx.2 (i.rev,0))).trans
        (zero_add _)
    have hiff (j : Fin n) : j.val+i.rev.val+(0 : Fin n).val+1=n ↔ j=i := by
      rw [Fin.val_rev,Fin.val_zero]
      omega
    unfold Splits at h
    simpa only [h,hiff,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      if_true] using he
  have hd := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (flat A).vecMulLinear) (LinearMap.ker (flat B).vecMulLinear)
  rw [hi,finrank_bot,add_zero] at hd
  have h₁ := kernel_size (flat A)
  have h₂ := kernel_size (flat B)
  by_cases hlo : LowAt c B
  · exact .inr hlo
  have hup : Above (orders B) (c+1) := fun i hi => le_of_not_gt fun hlt =>
    hlo ⟨i,by omega,hi⟩
  let e : Fin (n-(c+1)) → Fin n := fun i => ⟨c+1+i.val,by omega⟩
  have he (i : Fin n) (hi : c+1 ≤ i.val) : ∃ j, i = e j := by
    exact ⟨⟨i.val-(c+1),by omega⟩,Fin.ext (by simp only [e]; omega)⟩
  obtain ⟨i,hp,hne⟩ := pivot_pair (P:=LinearMap.ker (flat A).vecMulLinear)
    (Q:=LinearMap.ker (flat B).vecMulLinear) (by omega) (c+1) hup e he
  refine .inl ⟨i,?_,hp⟩
  by_contra! hhi
  obtain ⟨j,hj⟩ := he i hhi
  exact hne j hj

omit [NeZero n] in
private theorem separated_low {d : ℕ} (h : Splits A B) (hn : c+d < n)
    (ha : LowAt c A) (hb : LowAt d (turn B)) :
    False := by
  obtain ⟨i,hi,x,hx,hx',hx''⟩ := ha
  obtain ⟨j,hj,y,hy,hy',hy''⟩ := hb
  have hu : AxesPivot A i.val :=
    ⟨x,⟨⟨i,rfl,hx'⟩,hx''⟩,fun a b => congrFun hx (a,b)⟩
  have hv : AxesPivot (turn B) j.val :=
    ⟨y,⟨⟨j,rfl,hy'⟩,hy''⟩,fun a b => congrFun hy (a,b)⟩
  have hsum := axes_cross (fun a b c => by unfold turn; rw [h]; exact if_congr (by omega) rfl rfl)
    hu hv.swap
  omega

/-- With one extra dimension the three low pivots can be chosen on
the same side strictly below the midpoint. -/
theorem even_strict_profile (h : Splits A B) (hn : n=2*c) (hab : a+b < n+c)
    (ha : (flat A).rank ≤ a) (hb : (flat B).rank ≤ b)
    (ha' : (flat (turn A)).rank ≤ a) (hb' : (flat (turn B)).rank ≤ b)
    (ha'' : (flat (turn (turn A))).rank ≤ a) (hb'' : (flat (turn (turn B))).rank ≤ b) :
    LowModes (c-1) A ∨ LowModes (c-1) B := by
  have hn' := NeZero.pos n
  have hc : c-1 < n := by omega
  have hsum : a+b ≤ n+(c-1) := by omega
  have hlt : (c-1)+(c-1) < n := by omega
  have h₂ := split_low h.turn hc hsum ha' hb'
  have h₃ := split_low h.turn.turn hc hsum ha'' hb''
  rcases split_low h hc hsum ha hb with hx|hx
  · exact .inl ⟨hx,h₂.resolve_right (separated_low h hlt hx),
      h₃.resolve_right (fun hz => separated_low h.flip.turn.turn hlt hz hx)⟩
  · exact .inr ⟨hx,h₂.resolve_left (separated_low h.flip hlt hx),
      h₃.resolve_left (fun hz => separated_low h.turn.turn hlt hz hx)⟩

/-- No kernel vector leads at the last coordinate. -/
def NoTop (A : Table n K) : Prop := ∀ i : Fin n, i.val+1=n → ¬ orders A i

private theorem split_no_top (h : Splits A B) : NoTop A ∨ NoTop B := by
  have last_zero {T : Table n K} {i : Fin n} (hi : i.val+1=n) (hp : orders T i) :
      T i 0 0 = 0 := by
    obtain ⟨x,hx,hx',hx''⟩ := hp
    have hz : ∑ j, x j * T j 0 0 = 0 := congrFun hx (0,0)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hz
    · exact (mul_eq_zero.mp hz).resolve_left hx'
    intro j _ hj
    rw [hx'' j (by omega),zero_mul]
  by_cases ha : NoTop A
  · exact .inl ha
  unfold NoTop at ha
  push_neg at ha
  obtain ⟨i,hi,hp⟩ := ha
  refine .inr (fun j hj hq => ?_)
  obtain rfl : i = j := by omega
  have he := h i 0 0
  rw [last_zero hi hp,last_zero hi hq,zero_add,if_pos (by simp [hi])] at he
  exact zero_ne_one he

/-- Either two modes have a middle pivot and one lacks the last pivot,
or one has a middle pivot and all three lack the last pivot. -/
def HighShape (x y z u v w : Prop) : Prop :=
  (((x ∧ y) ∨ (y ∧ z) ∨ (z ∧ x)) ∧ (u ∨ v ∨ w)) ∨ ((x ∨ y ∨ z) ∧ u ∧ v ∧ w)

def HighModes (c : ℕ) (A : Table n K) : Prop :=
  Above (orders A) c ∧ Above (orders (turn A)) c ∧ Above (orders (turn (turn A))) c ∧
    HighShape (LowAt c A) (LowAt c (turn A)) (LowAt c (turn (turn A)))
      (NoTop A) (NoTop (turn A)) (NoTop (turn (turn A)))

private theorem shape_of_majority {x y z u v w x' y' z' u' v' w' : Prop}
    (hx : x ∨ x') (hy : y ∨ y') (hz : z ∨ z')
    (hu : u ∨ u') (hv : v ∨ v') (hw : w ∨ w')
    (ha : ¬ (x ∧ y ∧ z)) (hm : (x ∧ y) ∨ (y ∧ z) ∨ (z ∧ x)) :
    HighShape x y z u v w ∨ HighShape x' y' z' u' v' w' := by
  by_cases hh : u ∨ v ∨ w
  · exact .inl (.inl ⟨hm,hh⟩)
  push_neg at hh
  refine .inr (.inr ⟨?_,hu.resolve_left hh.1,hv.resolve_left hh.2.1,hw.resolve_left hh.2.2⟩)
  by_contra! hn
  exact ha ⟨hx.resolve_right hn.1,hy.resolve_right hn.2.1,hz.resolve_right hn.2.2⟩

private theorem shape_of_split {x y z u v w x' y' z' u' v' w' : Prop}
    (hx : x ∨ x') (hy : y ∨ y') (hz : z ∨ z')
    (hu : u ∨ u') (hv : v ∨ v') (hw : w ∨ w')
    (ha : ¬ (x ∧ y ∧ z)) (hb : ¬ (x' ∧ y' ∧ z')) :
    HighShape x y z u v w ∨ HighShape x' y' z' u' v' w' := by
  by_cases hm : (x ∧ y) ∨ (y ∧ z) ∨ (z ∧ x)
  · exact shape_of_majority hx hy hz hu hv hw ha hm
  apply Or.symm
  apply shape_of_majority hx.symm hy.symm hz.symm hu.symm hv.symm hw.symm hb
  rcases hx with x|x'
  · exact .inr (.inl ⟨hy.resolve_left (fun y => hm (.inl ⟨x,y⟩)),
      hz.resolve_left (fun z => hm (.inr (.inr ⟨z,x⟩)))⟩)
  rcases hy with y|y'
  · exact .inr (.inr ⟨hz.resolve_left (fun z => hm (.inr (.inl ⟨y,z⟩))),x'⟩)
  exact .inl ⟨x',y'⟩

omit [NeZero n] in
private theorem above_middle (h : Splits A B) (hn : n=2*c) (ha : ¬ LowModes c A)
    (h₂ : LowAt c (turn A) ∨ LowAt c (turn B))
    (h₃ : LowAt c (turn (turn A)) ∨ LowAt c (turn (turn B))) :
    Above (orders A) c := by
  intro i hi
  by_contra! hlow
  have hx : LowAt i.val A := ⟨i,le_rfl,hi⟩
  exact ha ⟨⟨i,hlow.le,hi⟩,h₂.resolve_right (separated_low h (by omega) hx),
    h₃.resolve_right (fun hz => separated_low h.flip.turn.turn (by omega) hz hx)⟩

omit [NeZero n] in
private theorem above_all (h : Splits A B) (hn : n=2*c) (ha : ¬ LowModes c A)
    (h₁ : LowAt c A ∨ LowAt c B) (h₂ : LowAt c (turn A) ∨ LowAt c (turn B))
    (h₃ : LowAt c (turn (turn A)) ∨ LowAt c (turn (turn B)))
    (hshape : HighShape (LowAt c A) (LowAt c (turn A)) (LowAt c (turn (turn A)))
      (NoTop A) (NoTop (turn A)) (NoTop (turn (turn A)))) : HighModes c A :=
  ⟨above_middle h hn ha h₂ h₃,
   above_middle h.turn hn (fun hx => ha ⟨hx.2.2,hx.1,hx.2.1⟩) h₃ h₁,
   above_middle h.turn.turn hn (fun hx => ha ⟨hx.2.1,hx.2.2,hx.1⟩) h₁ h₂,hshape⟩

/-- At the critical dimension either one side has three pivots through
the midpoint, or all pivots lie in the upper half and one side meets
the conditions on the middle and last positions. -/
theorem even_profile (h : Splits A B) (hn : n=2*c) (hab : a+b ≤ n+c)
    (ha : (flat A).rank ≤ a) (hb : (flat B).rank ≤ b)
    (ha' : (flat (turn A)).rank ≤ a) (hb' : (flat (turn B)).rank ≤ b)
    (ha'' : (flat (turn (turn A))).rank ≤ a) (hb'' : (flat (turn (turn B))).rank ≤ b) :
    LowModes c A ∨ LowModes c B ∨ HighModes c A ∨ HighModes c B := by
  have hn' := NeZero.pos n
  have hc : c < n := by omega
  have h₁ := split_low h hc hab ha hb
  have h₂ := split_low h.turn hc hab ha' hb'
  have h₃ := split_low h.turn.turn hc hab ha'' hb''
  by_cases hA : LowModes c A
  · exact .inl hA
  right
  by_cases hB : LowModes c B
  · exact .inl hB
  right
  rcases shape_of_split h₁ h₂ h₃ (split_no_top h) (split_no_top h.turn)
      (split_no_top h.turn.turn) hA hB with hX|hY
  · exact .inl (above_all h hn hA h₁ h₂ h₃ hX)
  · exact .inr (above_all h.flip hn hB h₁.symm h₂.symm h₃.symm hY)

end TongWorld.ArithmeticCuts.TriCut
