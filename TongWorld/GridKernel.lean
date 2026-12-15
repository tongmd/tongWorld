import TongWorld.SingularGrid
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # A primitive common kernel for all columns of a small residual -/

namespace TongWorld.ArithmeticCuts
open Matrix Submodule.IsPrincipal

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Expand the Gram determinant by choosing one column at each position.
Every summand contains a maximal minor, possibly with repeated columns. -/
private theorem gram_det_zero (F : Matrix I J ℤ)
    (hf : ∀ f : I → J, (F.submatrix id f).det = 0) :
    (F * Fᵀ).det = 0 := by
  calc
    _ = ∑ f : I → J, (F.submatrix id f).det * ∏ i, F i (f i) := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq, Finset.prod_univ_sum, Finset.mul_sum,
        Fintype.piFinset_univ, Finset.prod_mul_distrib, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hf]

omit [DecidableEq I] [Fintype J] in
private theorem primitive_left_kernel (F : Matrix I J ℤ) (v : I → ℤ)
    (hv : v ≠ 0) (hz : v ᵥ* F = 0) :
    ∃ x y : I → ℤ, (∑ i, y i * x i) = 1 ∧ x ᵥ* F = 0 := by
  let L : Ideal ℤ := Ideal.span (Set.range v)
  have hdiv (i : I) : generator L ∣ v i :=
    (mem_iff_generator_dvd L).mp (Ideal.subset_span ⟨i,rfl⟩)
  choose x hx using hdiv
  have hne : generator L ≠ 0 := by
    intro h
    apply hv
    ext i
    rw [hx i,h,zero_mul]
    rfl
  obtain ⟨y,hy⟩ := Ideal.mem_span_range_iff_exists_fun.mp (generator_mem L)
  refine ⟨x,y,?_,?_⟩
  · apply mul_left_cancel₀ hne
    rw [mul_one,Finset.mul_sum]
    refine Eq.trans ?_ hy
    exact Finset.sum_congr rfl fun i _ => by rw [hx i,mul_left_comm]
  · have hscale : v = generator L • x := funext hx
    rw [hscale,Matrix.vecMul_smul] at hz
    exact (smul_eq_zero.mp hz).resolve_left hne

/-- At fine enough precision every square choice of columns is singular.
One primitive integer relation therefore annihilates the entire residual. -/
theorem grid_kernel [Nonempty I] {d : ℕ} {η : ℝ}
    (H : I → J → ℤ) (a : I → ℤ) (b : J → ℤ)
    (hd : 0 < d) (he : 0 < η)
    (hf : (∑ i, ∑ j, ((d:ℝ)*(H i j:ℝ) - (a i:ℝ)*b j)^2) ≤
      (Fintype.card I:ℝ) * ((d:ℝ)*η)^2)
    (hs : (d:ℝ)*η^Fintype.card I < 1) :
    ∃ x y : I → ℤ, (∑ i, y i*x i) = 1 ∧
      ∀ j, (∑ i, x i*(H i j)) * (d:ℤ) = (∑ i, x i*a i)*b j := by
  let F : Matrix I J ℤ := Matrix.of fun i j => (d:ℤ)*H i j - a i*b j
  have hgram : (F * Fᵀ).det = 0 := by
    apply gram_det_zero
    intro f
    by_cases hi : Function.Injective f
    case neg =>
      unfold Function.Injective at hi
      push_neg at hi
      obtain ⟨i,j,hij,hne⟩ := hi
      exact Matrix.det_zero_of_column_eq hne (fun k => by simp [hij])
    let T : Matrix I I ℤ := Matrix.of fun i j => H i (f j)
    let A : Matrix I I ℤ := Matrix.of fun i j => a i * b (f j)
    let L : Matrix I Unit ℝ := Matrix.of fun i _ => (a i:ℝ)
    let Q : Matrix Unit I ℝ := Matrix.of fun _ j => (b (f j):ℝ)
    have hA : (Int.castRingHom ℝ).mapMatrix A = L * Q := by
      ext i j
      change (A i j:ℝ) = _
      simp [A,L,Q,Matrix.mul_apply]
    refine singular_grid_frobenius (R := 1) hd he _ T A rfl ?_ ?_ (by simpa using hs)
    · rw [hA]
      exact (Matrix.rank_mul_le_left L Q).trans ((Matrix.rank_le_card_width L).trans (by simp))
    · apply le_trans _ hf
      refine Finset.sum_le_sum fun i _ => ?_
      let g := fun j : J => ((d:ℝ)*(H i j:ℝ) - (a i:ℝ)*b j)^2
      have hl : ∑ j : I, g (f j) ≤ ∑ j : J, g j := by
        classical
        rw [← Finset.sum_image hi.injOn]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)
      simpa only [F,Matrix.submatrix_apply,id_eq,Matrix.of_apply,Int.cast_sub,
        Int.cast_mul,Int.cast_natCast] using hl
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hgram
  have hleft : v ᵥ* F = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [← dotProduct_mulVec, Matrix.mulVec_vecMul, hz, dotProduct_zero]
  obtain ⟨x,y,hy,hx⟩ := primitive_left_kernel F v hv hleft
  refine ⟨x,y,hy,fun j => ?_⟩
  have h : ∑ i, x i * ((d:ℤ)*H i j - a i*b j) = 0 := congrFun hx j
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc] at h
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Eq.trans _ (sub_eq_zero.mp h)
  exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _

end TongWorld.ArithmeticCuts
