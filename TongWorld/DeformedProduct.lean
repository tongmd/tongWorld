import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Choose

/-! # Products of commuting lifts of finite abelian translation tables -/

namespace TongWorld.ArithmeticCuts
open Matrix

/-- A family of commuting integral translation lifts with constant right
eigenvector and a common integral left eigenvector of mass B. -/
def DeformedTable (K : Type*) [Fintype K] [DecidableEq K] [AddCommGroup K]
    (M B : ℕ) : Prop :=
  ∃ (R : K → Matrix K K ℤ) (l : K → ℤ) (z : K),
    l z = 1 ∧ (∑ i, l i) = (B:ℤ) ∧ (∀ i j, R i * R j = R j * R i) ∧
    (∀ i, R i *ᵥ (fun _ => (1:ℤ)) = (fun _ => (1:ℤ))) ∧
    (∀ i, l ᵥ* R i = l) ∧
    (∀ i j k, (R i j k:ZMod M) = if j+i=k then 1 else 0)

/-- Form the product one entry at a time. Summation over the intermediate
index separates into the corresponding sums in the individual coordinates. -/
theorem deformed_product {J : Type*} [Fintype J] [DecidableEq J] (I : J → Type*)
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] [∀ j, AddCommGroup (I j)]
    (M : ℕ) (b : J → ℕ) (h : ∀ j, DeformedTable (I j) M (b j)) :
    DeformedTable (∀ j, I j) M (∏ j, b j) := by
  unfold DeformedTable at h
  choose R l z hz hl hc ho hf hm using h
  let A (i : ∀ j, I j) : Matrix (∀ j, I j) (∀ j, I j) ℤ :=
    Matrix.of fun j k => ∏ x, R x (i x) (j x) (k x)
  let w (i : ∀ j, I j) := ∏ x, l x (i x)
  have hA (i j s t : ∀ j, I j) :
      (A i * A j) s t = ∏ x, (R x (i x) * R x (j x)) (s x) (t x) := by
    simp only [Matrix.mul_apply,A,Matrix.of_apply,← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum
      (fun x (k : I x) => R x (i x) (s x) k * R x (j x) k (t x))).symm
  refine ⟨A,w,z,?_,?_,?_,?_,?_,?_⟩
  · simp [w,hz]
  · unfold w
    rw [← Fintype.prod_sum l,Nat.cast_prod]
    exact Finset.prod_congr rfl (fun x _ => hl x)
  · intro i j
    ext s t
    rw [hA,hA]
    exact Finset.prod_congr rfl fun x _ =>
      congrFun (congrFun (hc x (i x) (j x)) (s x)) (t x)
  · intro i
    funext s
    simp only [mulVec,dotProduct,mul_one,A,Matrix.of_apply]
    rw [← Fintype.prod_sum (fun x (k : I x) => R x (i x) (s x) k)]
    refine Finset.prod_eq_one (fun x _ => ?_)
    simpa only [mulVec,dotProduct,mul_one] using congrFun (ho x (i x)) (s x)
  · intro i
    funext t
    simp only [vecMul,dotProduct,A,w,Matrix.of_apply,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun x (k : I x) => l x k * R x (i x) k (t x))]
    exact Finset.prod_congr rfl fun x _ => congrFun (hf x (i x)) (t x)
  · intro i j k
    simp only [A,Matrix.of_apply,Int.cast_prod,hm]
    by_cases he : j+i=k
    · subst k
      simp
    rw [if_neg he]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)

/-- Reindex all matrices and the common left eigenvector through an additive
equivalence. The modulus and the mass are unchanged. -/
theorem deformed_transport {I K : Type*}
    [Fintype I] [DecidableEq I] [AddCommGroup I]
    [Fintype K] [DecidableEq K] [AddCommGroup K]
    {M B : ℕ} (e : I ≃+ K) (h : DeformedTable K M B) : DeformedTable I M B := by
  obtain ⟨R,l,z,hz,hl,hc,ho,hf,hm⟩ := h
  let A (i : I) := (R (e i)).submatrix e e
  have hA (i j s t : I) : (A i * A j) s t = (R (e i) * R (e j)) (e s) (e t) :=
    Equiv.sum_comp e.toEquiv (fun k => R (e i) (e s) k * R (e j) k (e t))
  refine ⟨A,fun x => l (e x),e.symm z,by simpa using hz,
    (Equiv.sum_comp e.toEquiv l).trans hl,?_,?_,?_,?_⟩
  · intro i j
    ext s t
    rw [hA,hA,hc]
  · intro i
    funext s
    exact (Equiv.sum_comp e.toEquiv (fun k => R (e i) (e s) k * 1)).trans
      (congrFun (ho (e i)) (e s))
  · intro i
    funext t
    exact (Equiv.sum_comp e.toEquiv (fun k => l k * R (e i) k (e t))).trans
      (congrFun (hf (e i)) (e t))
  · intro i j k
    simp only [A,Matrix.submatrix_apply,hm,← map_add,e.injective.eq_iff]

end TongWorld.ArithmeticCuts
