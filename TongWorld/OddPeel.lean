import TongWorld.OddAction
import TongWorld.OddSequence

/-! # Separating a modular recurrence into exact integer components -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- Removing a quadratic factor scales the sequence and modulus together. -/
theorem odd_peel {m : ℕ} (P : ℤ[X]) (b : ℤ) (x : ℕ → ℤ)
    (hi : ∃ (d : ℕ) (U V : ℤ[X]), 0 < d ∧ P*U = C (d:ℤ) + oddQuad b*V)
    (hx : ∀ k, (m:ℤ) ∣ oddAct (oddQuad b*P) x k) :
    ∃ (d : ℕ) (v : ℕ → ℤ), 0 < d ∧ (∀ k, seqQuad b v k = 0) ∧
      ∀ k, (↑(m*d:ℕ):ℤ) ∣ oddAct P ((d:ℤ) • x - v) k := by
  obtain ⟨d,U,V,hd,hu⟩ := hi
  have h : ∀ k, (m:ℤ) ∣ seqQuad b (oddAct P x) k := by
    simpa only [map_mul,Module.End.mul_apply,odd_act_quad] using hx
  obtain ⟨y,hy,hxy⟩ := odd_quad_lift b (oddAct P x) h
  have hy' : oddAct (oddQuad b) y = 0 := by
    funext k
    exact (odd_act_quad b y k).trans (hy k)
  have hyU (R : ℤ[X]) : oddAct (oddQuad b * R) y = 0 := by
    rw [mul_comm,map_mul,Module.End.mul_apply,hy',map_zero]
  refine ⟨d,oddAct U y,hd,fun k => ?_,fun k => ?_⟩
  · rw [← odd_act_quad,← Module.End.mul_apply,← map_mul,hyU]
    rfl
  rw [map_sub,map_smul,← Module.End.mul_apply,← map_mul,hu,map_add,
    LinearMap.add_apply,hyU,add_zero,show oddAct (C (d:ℤ)) = _ from aeval_C oddShift _,
    Module.algebraMap_end_apply,← smul_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    Nat.cast_mul,mul_comm (m:ℤ)]
  exact mul_dvd_mul_left _ (hxy k)

/-- Decompose on a common grid. The input sequence can be arbitrary,
provided it satisfies the product recurrence modulo m. -/
theorem odd_decomposition {ι : Type*} {m : ℕ} (c : ℤ) (a : ι → ℤ)
    (ha : Function.Injective a) (hl : ∀ i, 3 ≤ a i) (hc : ∀ i, c ≠ a i)
    (s : Finset ι) (x : ℕ → ℤ)
    (hx : ∀ k, (m:ℤ) ∣ oddAct ((X-1)*oddQuad c*(∏ i ∈ s, oddQuad (a i))) x k) :
    ∃ (d : ℕ) (u : ℕ → ℤ) (v : ι → ℕ → ℤ), 0 < d ∧
      (∀ k, seqCube c u k = 0) ∧ (∀ i ∈ s, ∀ k, seqQuad (a i) (v i) k = 0) ∧
      ∀ k, (↑(m*d:ℕ):ℤ) ∣ (d:ℤ)*x k - u (k+1) - ∑ i ∈ s, v i k := by
  classical
  induction s using Finset.induction_on generalizing m x with
  | empty =>
    simp only [Finset.prod_empty,mul_one,odd_act_cube] at hx
    obtain ⟨u,hu,he⟩ := odd_cube_lift c x hx
    exact ⟨1,u,fun _ _ => 0,one_pos,hu,by simp,by simpa using he⟩
  | @insert i t hi ih =>
    let P := (X-1)*oddQuad c*(∏ j ∈ t, oddQuad (a j))
    have hp : ∀ k, (m:ℤ) ∣ oddAct (oddQuad (a i)*P) x k := by
      unfold P
      rw [mul_left_comm]
      simpa only [Finset.prod_insert hi] using hx
    obtain ⟨d,y,hd,hy,hz⟩ := odd_peel P (a i) x
      (odd_inverse _ c a t (hl i) (hc i)
        (fun j hj he => hi (ha he ▸ hj))) hp
    obtain ⟨e,u,v,he,hu,hv,hr⟩ := ih _ hz
    let w (j : ι) (k : ℕ) := if j=i then (e:ℤ)*y k else v j k
    refine ⟨d*e,u,w,Nat.mul_pos hd he,hu,?_,fun k => ?_⟩
    · intro j hj k
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp only [seqQuad,w,if_true]
        unfold seqQuad at hy
        linear_combination (e:ℤ)*hy k
      · have hne : j ≠ i := fun h => hi (h ▸ hj)
        simpa only [seqQuad,w,if_neg hne] using hv j hj k
    have hsum : ∑ j ∈ t, w j k = ∑ j ∈ t, v j k :=
      Finset.sum_congr rfl (fun j hj => if_neg (show j ≠ i from fun h => hi (h ▸ hj)))
    rw [Finset.sum_insert hi,hsum,← Nat.mul_assoc,show w i k = (e:ℤ)*y k by simp [w]]
    convert hr k using 1
    simp only [Nat.cast_mul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

end TongWorld.ArithmeticCuts
