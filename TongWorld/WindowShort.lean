import Mathlib.Algebra.Polynomial.ofFn
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination

/-! # Short multiples of a monic polynomial over a finite residue ring -/

namespace TongWorld.ArithmeticCuts

open Polynomial

/-- If D = t^L, two of the (t^c+1)^L polynomials in the box have the
same remainder modulo G. The difference is nonzero over the integers
even when the degree c of G is zero. -/
theorem window_short {L c t D : ℕ} [NeZero D] [Nontrivial (ZMod D)] (hL : 0 < L) (hD : D = t^L)
    (G : Polynomial (ZMod D)) (hg : G.Monic) (hc : G.natDegree = c) :
    ∃ Y : ℤ[X], Y ≠ 0 ∧ Y.natDegree < L ∧
      (∀ i < L, |Y.coeff i| ≤ (↑(t^c:ℕ):ℤ)) ∧ G ∣ Y.map (Int.castRingHom (ZMod D)) := by
  let B := Fin L → Fin (t^c+1)
  let F (a : B) := ofFn L (fun i => ((a i).val:ℤ))
  let φ := Int.castRingHom (ZMod D)
  let r (a : B) := (F a).map φ %ₘ G
  let f (a : B) (i : Fin c) := (r a).coeff i
  have hs : Fintype.card (Fin c → ZMod D) < Fintype.card B := by
    simp only [B,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rw [hD,← pow_mul,Nat.mul_comm L c,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) hL.ne'
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hs
  have hr : r a = r b := by
    ext i
    by_cases hi : i < c
    · exact congrFun he ⟨i,hi⟩
    have h (x : B) : (r x).coeff i = 0 := by
      apply coeff_eq_zero_of_degree_lt
      refine (degree_modByMonic_lt _ hg).trans_le ?_
      rw [degree_eq_natDegree hg.ne_zero,hc]
      exact_mod_cast le_of_not_gt hi
    rw [h,h]
  refine ⟨F a-F b,?_,?_,?_,?_⟩
  · intro hz
    apply hne
    funext i
    have h := congrArg (fun P : ℤ[X] => P.coeff i) (sub_eq_zero.mp hz)
    simp only [F,ofFn_coeff_eq_val_of_lt _ i.isLt] at h
    exact Fin.ext (Int.ofNat_injective h)
  · exact (natDegree_sub_le _ _).trans_lt
      (max_lt (ofFn_natDegree_lt hL _) (ofFn_natDegree_lt hL _))
  · intro i hi
    simp only [F,coeff_sub,ofFn_coeff_eq_val_of_lt _ hi]
    have ha := (a ⟨i,hi⟩).isLt
    have hb := (b ⟨i,hi⟩).isLt
    rw [abs_le]
    omega
  · unfold r at hr
    rw [modByMonic_eq_sub_mul_div _ hg,modByMonic_eq_sub_mul_div _ hg] at hr
    refine ⟨(F a).map φ /ₘ G - (F b).map φ /ₘ G,?_⟩
    rw [Polynomial.map_sub,mul_sub]
    linear_combination hr

end TongWorld.ArithmeticCuts
