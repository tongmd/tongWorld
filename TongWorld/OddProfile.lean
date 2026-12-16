import TongWorld.TriDetect
import TongWorld.AxesCross
import Mathlib.Data.Finset.Sort

/-! # A low leading position in every mode of one summand -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix Module

variable {n c : ℕ} [NeZero n] {K : Type*} [Field K] {A B : Table n K}

/-- A nonzero kernel vector with leading index in the positions through c. -/
def LowAt (c : ℕ) (A : Table n K) : Prop := ∃ i : Fin n, i.val ≤ c ∧ orders A i

def LowModes (c : ℕ) (A : Table n K) : Prop :=
  LowAt c A ∧ LowAt c (turn A) ∧ LowAt c (turn (turn A))

private theorem odd_pair_low {a b : ℕ} (h : Splits A B) (hn : n = 2*c+1) (hab : a+b ≤ n+c)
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
  let a : Fin c → Fin n := fun i => ⟨c+1+i.val,by omega⟩
  have he (i : Fin n) (hi : c+1 ≤ i.val) : ∃ j, i = a j := by
    exact ⟨⟨i.val-(c+1),by omega⟩,Fin.ext (by simp only [a]; omega)⟩
  obtain ⟨i,hp,hne⟩ := pivot_pair (P:=LinearMap.ker (flat A).vecMulLinear)
    (Q:=LinearMap.ker (flat B).vecMulLinear) (by omega) (c+1) hup a he
  refine .inl ⟨i,?_,hp⟩
  by_contra! hhi
  obtain ⟨j,hj⟩ := he i hhi
  exact hne j hj

omit [NeZero n] in
private theorem odd_cross (hn : n = 2*c+1) (h : Splits A B) (ha : LowAt c A) (hb : LowAt c (turn B)) :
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

/-- The dimensions of the disjoint kernels sum to at least c+1.
They cannot fit in the last c coordinates. Crossed contractions keep the low
pivots of different modes on the same side of the split. -/
theorem odd_profile {a b : ℕ} (h : Splits A B) (hn : n = 2*c+1) (hab : a+b ≤ n+c)
    (ha : (flat A).rank ≤ a) (hb : (flat B).rank ≤ b)
    (ha' : (flat (turn A)).rank ≤ a) (hb' : (flat (turn B)).rank ≤ b)
    (ha'' : (flat (turn (turn A))).rank ≤ a) (hb'' : (flat (turn (turn B))).rank ≤ b) :
    LowModes c A ∨ LowModes c B := by
  have h₂ := odd_pair_low h.turn hn hab ha' hb'
  have h₃ := odd_pair_low h.turn.turn hn hab ha'' hb''
  rcases odd_pair_low h hn hab ha hb with hx|hx
  · exact .inl ⟨hx,h₂.resolve_right (odd_cross hn h hx),
      h₃.resolve_right (fun hz => odd_cross hn h.flip.turn.turn hz hx)⟩
  · exact .inr ⟨hx,h₂.resolve_left (odd_cross hn h.flip hx),
      h₃.resolve_left (fun hz => odd_cross hn h.turn.turn hz hx)⟩

omit [NeZero n] in
/-- Take the first k leading positions in increasing order. -/
theorem odd_marks {k : ℕ} [NeZero k] (ha : (flat A).rank + k ≤ n) (h : LowAt c A) :
    ∃ e : Fin k ↪o Fin n, (e 0).val ≤ c ∧ ∀ i, orders A (e i) := by
  classical
  let S := Finset.univ.filter (orders A)
  have hd : k ≤ S.card := by
    by_contra! hsmall
    have hdim := kernel_size (flat A)
    obtain ⟨i,hi,hne⟩ := pivot_many (P := LinearMap.ker (flat A).vecMulLinear)
      (by omega) (S.orderEmbOfFin rfl)
    have hh : i ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    obtain ⟨j,rfl⟩ := hh
    exact hne j rfl
  let e := S.orderEmbOfCardLe hd
  refine ⟨e,?_,fun i => (Finset.mem_filter.mp (S.orderEmbOfCardLe_mem hd i)).2⟩
  obtain ⟨a,ha,he⟩ := h
  have hk := NeZero.pos k
  have hle : e 0 ≤ a := by
    change S.orderEmbOfFin rfl ⟨0,hk.trans_le hd⟩ ≤ a
    rw [Finset.orderEmbOfFin_zero]
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  exact (Fin.le_def.mp hle).trans ha

end TongWorld.ArithmeticCuts.TriCut
