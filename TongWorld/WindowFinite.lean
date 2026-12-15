import TongWorld.WindowGlue
import Mathlib.Algebra.Polynomial.ofFn
import Mathlib.Algebra.GeomSum

/-! # Finite coefficient tests for monic covers of a cycle -/

namespace TongWorld.ArithmeticCuts

open Polynomial Finset

/-- The vector lists the coefficients strictly below the leading term. -/
noncomputable def windowPoly (m L : ℕ) (v : Fin L → ZMod m) : Polynomial (ZMod m) :=
  X^L + ofFn L v

def CoverTest (n m L R : ℕ) [NeZero m] : Prop :=
  ∃ a : Fin L → ZMod m, ∃ b : Fin R → ZMod m,
    (windowPoly m L a * windowPoly m R b) %ₘ (X^n - 1) = 0

private theorem window_poly_spec {m L : ℕ} [Nontrivial (ZMod m)] (v : Fin L → ZMod m) :
    (windowPoly m L v).Monic ∧ (windowPoly m L v).natDegree = L := by
  refine ⟨monic_X_pow_add (ofFn_degree_lt v),?_⟩
  unfold windowPoly
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact ofFn_degree_lt v),
    natDegree_X_pow]

private theorem window_poly_repr {m L : ℕ} {P : Polynomial (ZMod m)}
    (hp : P.Monic) (hd : P.natDegree = L) :
    windowPoly m L (fun i => P.coeff i.val) = P := by
  unfold windowPoly
  rw [ofFn_eq_sum_monomial]
  simp only [← C_mul_X_pow_eq_monomial]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X^i)]
  exact (hd ▸ hp.as_sum).symm

/-- The finite search is exhaustive, including factors of degree zero. -/
theorem window_cover_test {n m L R : ℕ} [NeZero m] (hn : 0 < n) (hm : 2 ≤ m) :
    WindowCover n m L R ↔ CoverTest n m L R := by
  letI : Fact (1 < m) := ⟨hm⟩
  have h : (X^n-1 : Polynomial (ZMod m)).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod m) hn.ne'
  constructor
  · rintro ⟨P,Q,hP,dP,hQ,dQ,hdiv⟩
    refine ⟨fun i => P.coeff i.val,fun i => Q.coeff i.val,?_⟩
    rw [window_poly_repr hP dP,window_poly_repr hQ dQ]
    exact (modByMonic_eq_zero_iff_dvd h).mpr hdiv
  · rintro ⟨a,b,hrem⟩
    exact ⟨_,_,(window_poly_spec a).1,(window_poly_spec a).2,(window_poly_spec b).1,
      (window_poly_spec b).2,(modByMonic_eq_zero_iff_dvd h).mp hrem⟩

private def windowVector {m L : ℕ} (v : Fin L → ZMod m) (i : Fin (L+1)) : ZMod m :=
  if h : i.val < L then v ⟨i.val,h⟩ else 1

private theorem windowPoly_sum {m L : ℕ} (v : Fin L → ZMod m) :
    windowPoly m L v = ∑ i, C (windowVector v i)*X^i.val := by
  rw [Fin.sum_univ_castSucc,add_comm,windowPoly,ofFn_eq_sum_monomial]
  simp [windowVector,← C_mul_X_pow_eq_monomial]

private def windowConvolution {m L R : ℕ} (n : ℕ) [NeZero n]
    (a : Fin L → ZMod m) (b : Fin R → ZMod m) (k : Fin n) : ZMod m :=
  ∑ i : Fin (L+1), ∑ j : Fin (R+1),
    if (⟨(i.val+j.val)%n,Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = k
    then windowVector a i * windowVector b j else 0

private theorem window_reduce {m : ℕ} (n k : ℕ) :
    (X^n-1 : Polynomial (ZMod m)) ∣ X^k - X^(k%n) := by
  have h : (X : Polynomial (ZMod m))^k = X^(k%n)*(X^n)^(k/n) := by
    rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [h,← mul_sub_one]
  exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one _ _) _

private theorem window_vector_test {n m L R : ℕ} [NeZero n] [Nontrivial (ZMod m)]
    (a : Fin L → ZMod m) (b : Fin R → ZMod m) :
    (windowPoly m L a * windowPoly m R b) %ₘ (X^n - 1) = 0 ↔
      ∀ k, windowConvolution n a b k = 0 := by
  let W := windowConvolution n a b
  have hw : ofFn n W = ∑ i : Fin (L+1), ∑ j : Fin (R+1),
      C (windowVector a i * windowVector b j) * X^((i.val+j.val)%n) := by
    rw [ofFn_eq_sum_monomial]
    simp only [W,windowConvolution,← C_mul_X_pow_eq_monomial,map_sum,Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [apply_ite C,_root_.map_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  have hd : (X^n-1) ∣ windowPoly m L a * windowPoly m R b - ofFn n W := by
    rw [hw,windowPoly_sum,windowPoly_sum,sum_mul,← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rw [mul_sum,← sum_sub_distrib]
    refine dvd_sum fun j _ => ?_
    rw [mul_mul_mul_comm,← _root_.map_mul,← pow_add,← mul_sub]
    exact dvd_mul_of_dvd_right (window_reduce _ _) _
  have h : (X^n-1 : Polynomial (ZMod m)).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod m) (NeZero.ne n)
  have he : (ofFn n W) %ₘ (X^n - 1) = ofFn n W := by
    apply (modByMonic_eq_self_iff h).mpr
    have hn : (X^n-1 : Polynomial (ZMod m)).degree = n := by
      simpa using degree_X_pow_sub_C (NeZero.pos n) (1 : ZMod m)
    rw [hn]
    exact ofFn_degree_lt W
  rw [modByMonic_eq_zero_iff_dvd h,dvd_iff_dvd_of_dvd_sub hd,
    ← modByMonic_eq_zero_iff_dvd h,he]
  constructor
  · intro hzero
    have hW : W = 0 := injective_ofFn n (by rw [hzero,ofFn_zero])
    exact fun k => congrFun hW k
  · intro hz
    rw [show W = 0 from funext hz,ofFn_zero]

/-- Decide the remainder test by cyclic convolution of finite coefficient
vectors, without evaluating the noncomputable polynomial division operation. -/
instance (n m L R : ℕ) [NeZero m] : Decidable (CoverTest n m L R) := by
  by_cases hm : m = 1
  · subst m
    exact isTrue ⟨0,0,Subsingleton.elim _ _⟩
  letI : Fact (1 < m) := ⟨by have := NeZero.pos m; omega⟩
  by_cases hn : n = 0
  · subst n
    refine isFalse ?_
    rintro ⟨a,b,h⟩
    rw [pow_zero,sub_self,modByMonic_zero] at h
    exact ((window_poly_spec a).1.mul (window_poly_spec b).1).ne_zero h
  letI : NeZero n := ⟨hn⟩
  apply decidable_of_iff (∃ a : Fin L → ZMod m, ∃ b : Fin R → ZMod m,
    ∀ k, windowConvolution n a b k = 0)
  exact exists_congr fun _ => exists_congr fun _ => (window_vector_test _ _).symm

end TongWorld.ArithmeticCuts
