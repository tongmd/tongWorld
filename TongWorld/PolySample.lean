import TongWorld.PolyDetect
import TongWorld.TriVolume
import Mathlib.Algebra.Polynomial.Roots

/-! # Sampling a polynomial mode change on integer tensors -/

namespace TongWorld.ArithmeticCuts.TriCut
open Polynomial Matrix Finset

variable {n m p : ℕ}

private theorem det_bound {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℤ[X]} {r : ℕ} (h : ∀ i j, (M i j).natDegree ≤ r) :
    M.det.natDegree ≤ Fintype.card I * r := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hp : natDegree (∏ i : I, M (σ i) i) ≤ Fintype.card I * r :=
    (natDegree_prod_le univ (fun i => M (σ i) i)).trans
      (by simpa using (sum_le_card_nsmul (univ : Finset I) (fun i => natDegree (M (σ i) i)) r
        (fun i _ => h _ _)))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
  · rwa [he,one_smul]
  · rwa [he,Units.neg_smul,one_smul,natDegree_neg]

private theorem witness_bound (U V W : Rows n ℤ[X]) :
    ∃ r : ℕ, ∀ (F : Table n ℤ) (s : Fin 3 → Fin n) (u v : Arm n m),
      (test s (mix (change C F) U V W) u v).det.natDegree ≤ r := by
  let q (p : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)) :=
    natDegree (U p.1.1 p.1.2 * V p.2.1.1 p.2.1.2 * W p.2.2.1 p.2.2.2)
  obtain ⟨r,hr⟩ := (Set.finite_range q).bddAbove
  refine ⟨Fintype.card (Fin m ⊕ Fin m)*r,fun F s u v => det_bound ?_⟩
  have he (i j k : Fin n) : natDegree (mix (change C F) U V W i j k) ≤ r := by
    unfold mix
    refine natDegree_sum_le_of_forall_le _ _ fun a _ =>
      natDegree_sum_le_of_forall_le _ _ fun b _ =>
      natDegree_sum_le_of_forall_le _ _ fun c _ => ?_
    refine natDegree_mul_le.trans ?_
    simpa only [change,natDegree_C,add_zero] using
      (show natDegree (U i a*V j b*W k c) ≤ r from
        hr (Set.mem_range_self ((i,a),(j,b),(k,c))))
  intro i j
  simp only [test,of_apply,cut]
  split_ifs
  · simp
  · exact he _ _ _
  · rw [natDegree_neg]; exact he _ _ _

/-- The sample bound is independent of the entries of the integral tensor. -/
theorem poly_sample (U V W : Rows n ℤ[X]) :
    ∃ r : ℕ, ∀ (F : Table n ℤ) (s : Fin 3 → Fin n) (u v : Arm n m),
      (test s (mix (change C F) U V W) u v).det ≠ 0 →
        ∃ t : Fin (r+1), (test s (modeChange F
          (push (evalRingHom (t.val:ℤ)) U) (push (evalRingHom (t.val:ℤ)) V)
          (push (evalRingHom (t.val:ℤ)) W)) u v).det ≠ 0 := by
  obtain ⟨r,hr⟩ := witness_bound (m:=m) U V W
  refine ⟨r,fun F s u v h => ?_⟩
  by_contra! hz
  refine h (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f:=fun t : Fin (r+1) => (t.val:ℤ)) (fun _ _ he => Fin.ext (Int.ofNat_inj.mp he)) ?_ ?_)
  · intro t
    let f := evalRingHom (t.val:ℤ)
    have ht : change f (change C F) = F := by funext i j k; simp [change,f]
    change f _ = 0
    rw [map_test,change_mix,ht]
    exact hz t
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (hr _ _ _ _)

variable [Fact p.Prime]

/-- Pick one integral polynomial witness per residue tensor. It works
for all integral lifts before sampling. -/
theorem poly_lift {B : Table n (ZMod p)} (h : PolyDetected m B) :
    ∃ (U V W : Rows n ℤ[X]) (s : Fin 3 → Fin n) (u v : Arm n m),
      ∀ F : Table n ℤ, reduce p F = B →
        (test s (mix (change C F) U V W) u v).det ≠ 0 := by
  obtain ⟨A,D,E,s,u,v,he⟩ := h
  let f := mapRingHom (Int.castRingHom (ZMod p))
  have sur : Function.Surjective f := by
    apply Polynomial.map_surjective
    intro z
    exact ⟨(z.val:ℤ),by simp [ZMod.natCast_zmod_val]⟩
  have rows (Q : Rows n (ZMod p)[X]) : ∃ U, push f U = Q := by
    choose U hU using fun i j => sur (Q i j)
    exact ⟨U,funext fun i => funext fun j => hU i j⟩
  obtain ⟨U,hU⟩ := rows A
  obtain ⟨V,hV⟩ := rows D
  obtain ⟨W,hW⟩ := rows E
  refine ⟨U,V,W,s,u,v,fun F hF hz => he ?_⟩
  have hb : change f (change C F) = change C B := by
    rw [←hF]
    funext i j k
    simp [f,change,reduce]
  have hh := congrArg f hz
  rw [map_test,change_mix,hb,hU,hV,hW,map_zero] at hh
  exact hh

end TongWorld.ArithmeticCuts.TriCut
