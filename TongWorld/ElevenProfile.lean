import TongWorld.TriDetect
import TongWorld.AxesCross
import Mathlib.Data.Finset.Sort

/-! # A low leading position in every mode of one summand -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix Module

variable {K : Type*} [Field K] {A B : Table 11 K}

/-- A nonzero kernel vector with leading index in the first six positions. -/
def ElevenLow (A : Table 11 K) : Prop := ∃ i : Fin 11, i.val ≤ 5 ∧ orders A i

def ElevenLowModes (A : Table 11 K) : Prop :=
  ElevenLow A ∧ ElevenLow (turn A) ∧ ElevenLow (turn (turn A))

private theorem eleven_pair_low {a b : ℕ} (h : Splits A B) (hab : a+b ≤ 16)
    (ha : (flat A).rank ≤ a) (hb : (flat B).rank ≤ b) : ElevenLow A ∨ ElevenLow B := by
  have hi : LinearMap.ker (flat A).vecMulLinear ⊓
      LinearMap.ker (flat B).vecMulLinear = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    funext i
    have he : ∑ j, x j * (A j i.rev 0 + B j i.rev 0) = 0 := by
      simp only [mul_add,Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) (congrFun hx.1 (i.rev,0)) (congrFun hx.2 (i.rev,0))).trans
        (zero_add _)
    have hiff (j : Fin 11) : j.val+i.rev.val+(0 : Fin 11).val+1=11 ↔ j=i := by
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
  by_cases hlo : ElevenLow B
  · exact .inr hlo
  have hup : Above (orders B) 6 := fun i hi => le_of_not_gt fun hlt =>
    hlo ⟨i,by omega,hi⟩
  obtain ⟨i,hp,hne⟩ := pivot_pair (P:=LinearMap.ker (flat A).vecMulLinear)
    (Q:=LinearMap.ker (flat B).vecMulLinear) (by omega) 6 hup ![6,7,8,9,10] (by decide)
  have hne' : i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 := ⟨hne 0,hne 1,hne 2,hne 3,hne 4⟩
  exact .inl ⟨i,by omega,hp⟩

private theorem eleven_cross (h : Splits A B) (ha : ElevenLow A) (hb : ElevenLow (turn B)) :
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

/-- The dimensions of the disjoint kernels sum to at least six.
They cannot fit in the last five coordinates. Crossed contractions keep the low
pivots of different modes on the same side of the split. -/
theorem eleven_profile {a b : ℕ} (h : Splits A B) (hab : a+b ≤ 16)
    (ha : (flat A).rank ≤ a) (hb : (flat B).rank ≤ b)
    (ha' : (flat (turn A)).rank ≤ a) (hb' : (flat (turn B)).rank ≤ b)
    (ha'' : (flat (turn (turn A))).rank ≤ a) (hb'' : (flat (turn (turn B))).rank ≤ b) :
    ElevenLowModes A ∨ ElevenLowModes B := by
  have h₂ := eleven_pair_low h.turn hab ha' hb'
  have h₃ := eleven_pair_low h.turn.turn hab ha'' hb''
  rcases eleven_pair_low h hab ha hb with hx|hx
  · exact .inl ⟨hx,h₂.resolve_right (eleven_cross h hx),
      h₃.resolve_right (fun hz => eleven_cross h.flip.turn.turn hz hx)⟩
  · exact .inr ⟨hx,h₂.resolve_left (eleven_cross h.flip hx),
      h₃.resolve_left (fun hz => eleven_cross h.turn.turn hz hx)⟩

/-- Take the first k leading positions in increasing order. -/
theorem eleven_marks {k : ℕ} [NeZero k] (ha : (flat A).rank + k ≤ 11) (h : ElevenLow A) :
    ∃ e : Fin k ↪o Fin 11, (e 0).val ≤ 5 ∧ ∀ i, orders A (e i) := by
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
