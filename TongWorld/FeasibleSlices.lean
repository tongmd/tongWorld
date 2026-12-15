import TongWorld.SliceGrid

/-! # Integral slices from a feasible product at high precision -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I] {m d : ℕ} {ε : ℝ}

/-- Flatten across the middle coordinate. The same relation applies to every
slice and every column, since the grid lemma treats all columns at once. -/
private theorem slice_relation (H F : I → I → I → ℤ) (v : I → ℤ) (t : I → I → ℤ)
    (hd : 0 < d) (he : 0 < ε)
    (heq : ∀ i j k, F i j k = (d:ℤ)*H i j k - v j*t i k)
    (hf : (∑ i, ∑ j, ∑ k, (F i j k:ℝ)^2) ≤ (d:ℝ)^2 * (ε^2 * (Fintype.card I:ℝ)^2))
    (hs : (d:ℝ)*(Real.sqrt (Fintype.card I)*ε)^Fintype.card I < 1) :
    ∃ y : I → ℤ, (∃ u : I → ℤ, (∑ j, u j*y j) = 1) ∧ ∀ i k, (∑ j, y j*F i j k) = 0 := by
  have hn : 0 < Fintype.card I := Fintype.card_pos
  obtain ⟨y,u,hu,hy⟩ := grid_kernel (J := I × I) (fun j p => H p.1 j p.2)
    v (fun p => t p.1 p.2) hd (by positivity : 0 < Real.sqrt (Fintype.card I)*ε)
    (by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp only [heq, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hf
      refine hf.trans_eq ?_
      simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring) hs
  refine ⟨y, ⟨u,hu⟩, fun i k => ?_⟩
  refine Eq.trans ?_ (sub_eq_zero.mpr (hy (i,k)))
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [heq]; ring

/-- The lift agrees with the addition table modulo m, and both primitive
relations hold for the same integral residual on the denominator grid. -/
theorem feasible_slices (he : 0 < ε) (hf : MergeFeasible (fun i j : I => i+j) m d ε)
    (hs : (d:ℝ)*(Real.sqrt (Fintype.card I)*ε)^Fintype.card I < 1) :
    ∃ s : SliceGrid I d, (∀ i j k, (s.H i j k : ZMod m) = if i+j=k then 1 else 0) ∧
      (∀ i j k, |(s.F i j k:ℝ)| ≤ (d:ℝ)*(ε*Fintype.card I)) := by
  obtain ⟨hd,a,b,c,A,G,E,ha,ht,hE⟩ := hf
  obtain ⟨u,v,w,hw⟩ := integral_outer A (fun i => (d:ℝ)*a i) b c (by
    intro i j k
    rw [mul_assoc, mul_assoc,← mul_assoc (a i),ha,mul_div_cancel₀ _ (by positivity)])
  let H (i j k : I) : ℤ := (if i+j=k then 1 else 0) - m*G i j k
  let F (i j k : I) : ℤ := (d:ℤ)*H i j k - A i j k
  have heq (i j k : I) : (F i j k:ℝ) = (d:ℝ)*E i j k := by
    have hz : (A i j k:ℝ) = (d:ℝ)*(a i*b j*c k) := by
      rw [ha, mul_div_cancel₀ _ (by positivity)]
    simp only [F, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hz]
    rw [← mul_sub]
    congr 1
    simp only [H,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_mul,Int.cast_natCast]
    linarith only [ht i j k]
  have hF : (∑ i, ∑ j, ∑ k, (F i j k:ℝ)^2) ≤ (d:ℝ)^2 * (ε^2 * (Fintype.card I:ℝ)^2) := by
    simp only [heq,mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  obtain ⟨y,py,hy⟩ := slice_relation H F v (fun i k => u i*w k) hd he
    (by intros; simp only [F,hw]; ring) hF hs
  obtain ⟨z,pz,hz⟩ := slice_relation (fun i k j => H i j k) (fun i k j => F i j k)
    w (fun i j => u i*v j) hd he (by intros; simp only [F,hw]; ring)
    (by refine le_trans ?_ hF; exact le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_comm)) hs
  refine ⟨⟨fun i => Matrix.of (H i),fun i => Matrix.of (F i),u,v,w,y,z,hd,?_,py,pz,?_,?_⟩,?_,?_⟩
  · intro i
    ext j k
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, F, hw, mul_assoc]
  · exact fun i => funext (hy i)
  · intro i
    ext j
    change (∑ k, F i j k*z k) = 0
    simpa only [mul_comm (z _)] using hz i j
  · intro i j k
    simp [H]
  · intro i j k
    change |(F i j k:ℝ)| ≤ _
    rw [heq,abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow]
    refine le_trans ?_ hE
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => ∑ y, ∑ z, E x y z^2)
      (fun _ _ => by positivity) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => ∑ z, E i y z^2)
      (fun _ _ => by positivity) (Finset.mem_univ j))
    exact Finset.single_le_sum (fun z _ => sq_nonneg (E i j z)) (Finset.mem_univ k)

end TongWorld.ArithmeticCuts
