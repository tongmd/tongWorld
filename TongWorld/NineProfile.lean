import TongWorld.TriDetect
import TongWorld.AxesCross

/-! # A low leading position in every mode of one summand -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix Module

variable {K : Type*} [Field K] {A B : Table 9 K}

/-- A nonzero kernel vector with leading index in the first five positions. -/
def NineLow (A : Table 9 K) : Prop := ∃ i : Fin 9, i.val ≤ 4 ∧ orders A i

def NineLowModes (A : Table 9 K) : Prop :=
  NineLow A ∧ NineLow (turn A) ∧ NineLow (turn (turn A))

private theorem nine_pair_low (h : Splits A B)
    (ha : (flat A).rank ≤ 6) (hb : (flat B).rank ≤ 7) : NineLow A ∨ NineLow B := by
  have hi : LinearMap.ker (flat A).vecMulLinear ⊓
      LinearMap.ker (flat B).vecMulLinear = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    funext i
    have he : ∑ j, x j * (A j i.rev 0 + B j i.rev 0) = 0 := by
      simp only [mul_add,Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) (congrFun hx.1 (i.rev,0)) (congrFun hx.2 (i.rev,0))).trans
        (zero_add _)
    have hiff (j : Fin 9) : j.val+i.rev.val+(0 : Fin 9).val+1=9 ↔ j=i := by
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
  by_cases hlo : NineLow B
  · exact .inr hlo
  have hab : Above (orders B) 5 := fun i hi => le_of_not_gt fun hlt =>
    hlo ⟨i,by omega,hi⟩
  obtain ⟨i,hp,hne⟩ := pivot_pair (P:=LinearMap.ker (flat A).vecMulLinear)
    (Q:=LinearMap.ker (flat B).vecMulLinear) (by omega) 5 hab ![5,6,7,8] (by decide)
  have hne' : i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 := ⟨hne 0,hne 1,hne 2,hne 3⟩
  exact .inl ⟨i,by omega,hp⟩

private theorem nine_cross (h : Splits A B) (ha : NineLow A) (hb : NineLow (turn B)) :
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

/-- Disjoint kernels of dimensions at least three and two cannot both
fit in the last four coordinates. Crossed contractions keep the low
pivots of different modes on the same side of the split. -/
theorem nine_profile (h : Splits A B)
    (ha : (flat A).rank ≤ 6) (hb : (flat B).rank ≤ 7)
    (ha' : (flat (turn A)).rank ≤ 6) (hb' : (flat (turn B)).rank ≤ 7)
    (ha'' : (flat (turn (turn A))).rank ≤ 6) (hb'' : (flat (turn (turn B))).rank ≤ 7) :
    NineLowModes A ∨ NineLowModes B := by
  have h₂ := nine_pair_low h.turn ha' hb'
  have h₃ := nine_pair_low h.turn.turn ha'' hb''
  rcases nine_pair_low h ha hb with hx|hx
  · exact .inl ⟨hx,h₂.resolve_right (nine_cross h hx),
      h₃.resolve_right (fun hz => nine_cross h.flip.turn.turn hz hx)⟩
  · exact .inr ⟨hx,h₂.resolve_left (nine_cross h.flip hx),
      h₃.resolve_left (fun hz => nine_cross h.turn.turn hz hx)⟩

end TongWorld.ArithmeticCuts.TriCut
