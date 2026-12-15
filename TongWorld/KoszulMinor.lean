import TongWorld.KoszulTable
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-! # Invertibility of the Koszul minor for two shifts and the identity -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {l : ℕ} {K : Type*} [Field K]

/-- A row need agree with a coordinate projection only on the support
of the vector. This leaves the corner entries unrestricted. -/
private theorem koszul_at (M : Matrix (Fin (l+1)) (Fin (l+1)) K) (v : Fin (l+1) → K)
    (i a : Fin (l+1)) (h : ∀ j, v j ≠ 0 → M i j = if j = a then 1 else 0) :
    (M *ᵥ v) i = v a := by
  change ∑ j, M i j * v j = _
  trans ∑ j, (if j = a then 1 else 0) * v j
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : v j = 0
    · simp [hj]
    rw [h j hj]
  simp [ite_mul]

private theorem koszul_kernel (W P Q : Matrix (Fin (l+1)) (Fin (l+1)) K)
    (v : KoszulIndex l → K) (hv : koszulMinor W P Q *ᵥ v = 0) :
    let x := fun i => v (.inl i)
    let y := fun i => v (.inr (.inl i))
    let a := v (.inr (.inr false))
    let b := v (.inr (.inr true))
    (∀ i, (P *ᵥ y) i = Q i 0 * a + Q i (Fin.last l) * b) ∧
    (∀ i, (P *ᵥ x) i = W i 0 * a + W i (Fin.last l) * b) ∧
    ∀ c, (Q *ᵥ x) (koszulEnd l c) = (W *ᵥ y) (koszulEnd l c) := by
  refine ⟨fun i => ?_,fun i => ?_,fun c => ?_⟩
  · have h := congrFun hv (.inl i)
    simp [KoszulIndex,koszulMinor,mulVec,dotProduct,Fintype.sum_sum_type,
      Fintype.sum_bool,koszulEnd] at h
    simp only [mulVec,dotProduct]
    linear_combination h
  · have h := congrFun hv (.inr (.inl i))
    simp [KoszulIndex,koszulMinor,mulVec,dotProduct,Fintype.sum_sum_type,
      Fintype.sum_bool,koszulEnd] at h
    simp only [mulVec,dotProduct]
    linear_combination -h
  · have h := congrFun hv (.inr (.inr c))
    simp [KoszulIndex,koszulMinor,mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_bool] at h
    simp only [mulVec,dotProduct]
    linear_combination h

theorem koszul_minor_unit (hl : 2 ≤ l) (W P Q : Matrix (Fin (l+1)) (Fin (l+1)) K)
    (hW : ∀ i j, i ≠ 0 → j ≠ Fin.last l → W i j = if j.val+1=i.val then 1 else 0)
    (hP : ∀ i j, i ≠ 0 ∨ j ≠ Fin.last l → P i j = if j=i then 1 else 0)
    (hQ : ∀ i j, i ≠ 0 ∨ j ≠ Fin.last l → Q i j = if j.val=i.val+1 then 1 else 0) :
    (koszulMinor W P Q).det ≠ 0 := by
  intro hdet
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x := fun i => v (.inl i)
  let y := fun i => v (.inr (.inl i))
  let a := v (.inr (.inr false))
  let b := v (.inr (.inr true))
  obtain ⟨hy,hx,hend⟩ := koszul_kernel W P Q v hker
  let last := Fin.last l
  let prev : Fin (l+1) := ⟨l-1,by omega⟩
  let next : Fin (l+1) := ⟨1,by omega⟩
  change ∀ i, (P *ᵥ y) i = Q i 0 * a + Q i last * b at hy
  change ∀ i, (P *ᵥ x) i = W i 0 * a + W i last * b at hx
  have zval : (0 : Fin (l+1)).val = 0 := rfl
  have lastval : last.val = l := rfl
  have prevval : prev.val = l-1 := rfl
  have nextval : next.val = 1 := rfl
  have hlast : last ≠ 0 := by omega
  have hprev : prev ≠ 0 := by omega
  have hnext : next ≠ 0 := by omega
  have pid (u : Fin (l+1) → K) (i : Fin (l+1)) (hi : i ≠ 0 ∨ u last = 0) :
      (P *ᵥ u) i = u i := by
    refine koszul_at P u i i fun j hj => hP i j ?_
    exact hi.imp_right fun hu he => hj (he.symm ▸ hu)
  have qzero (i : Fin (l+1)) : Q i 0 = 0 := by
    rw [hQ _ _ (.inr hlast.symm),if_neg (by omega)]
  have qlast (j : Fin (l+1)) : Q last j = 0 := by
    rw [hQ _ _ (.inl hlast),if_neg (by omega)]
  have hyl : y last = 0 := by
    rw [← pid y last (.inl hlast),hy,qlast,qlast,zero_mul,zero_mul,zero_add]
  have hyp : y prev = 0 := by
    have hw : (W *ᵥ y) last = y prev := by
      refine koszul_at W y last prev fun j hj => ?_
      rw [hW last j hlast (fun he => hj ((congrArg y he).trans hyl))]
      exact if_congr (by omega) rfl rfl
    have hq : (Q *ᵥ x) last = 0 := by simp [mulVec,dotProduct,qlast]
    exact hw.symm.trans ((hend true).symm.trans hq)
  have hb : b = 0 := by
    have hq : Q prev last = 1 := by
      rw [hQ _ _ (.inl hprev),if_pos (by omega)]
    have he := (pid y prev (.inl hprev)).symm.trans (hy prev)
    rw [hyp,qzero,hq,one_mul,zero_mul,zero_add] at he
    exact he.symm
  have hy0 (i) : y i = 0 := by
    rw [← pid y i (.inr hyl),hy,qzero,hb,zero_mul,mul_zero,zero_add]
  have hxl : x last = 0 := by
    have hw : W last 0 = 0 := by
      rw [hW _ _ hlast hlast.symm,if_neg (by omega)]
    rw [← pid x last (.inl hlast),hx,hw,hb,zero_mul,mul_zero,zero_add]
  have hxn : x next = 0 := by
    have hq : (Q *ᵥ x) 0 = x next := by
      refine koszul_at Q x 0 next fun j hj => ?_
      rw [hQ 0 j (.inr (fun he => hj ((congrArg x he).trans hxl)))]
      exact if_congr (by omega) rfl rfl
    have hw : (W *ᵥ y) 0 = 0 := by simp [mulVec,dotProduct,hy0]
    exact hq.symm.trans ((hend false).trans hw)
  have ha : a = 0 := by
    have hw : W next 0 = 1 := by
      rw [hW _ _ hnext hlast.symm,if_pos (by omega)]
    have he := (pid x next (.inl hnext)).symm.trans (hx next)
    rw [hxn,hw,hb,one_mul,mul_zero,add_zero] at he
    exact he.symm
  have hx0 (i) : x i = 0 := by
    rw [← pid x i (.inr hxl),hx,ha,hb,mul_zero,mul_zero,zero_add]
  apply hv
  funext i
  rcases i with i|i|(_|_)
  · exact hx0 i
  · exact hy0 i
  · exact ha
  · exact hb

end TongWorld.ArithmeticCuts
