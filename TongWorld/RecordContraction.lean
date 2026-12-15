import TongWorld.GridKernel
import TongWorld.ResidueContraction

/-! # Maximal minors in two unfoldings determine the residues of the numerator -/

namespace TongWorld.ArithmeticCuts
variable {I : Type*} [Fintype I] [AddCommGroup I] [DecidableEq I] {m d : ℕ} {ε : ℝ}

/-- A common relation on every column of the first flattening. -/
private theorem merge_kernel (H : I → I → I → ℤ) (a b c : I → ℤ)
    (hd : 0 < d) (he : 0 < ε)
    (hf : (∑ i, ∑ j, ∑ k, ((d:ℝ)*(H i j k:ℝ) - (a i:ℝ)*b j*c k)^2) ≤
      (d:ℝ)^2 * (ε^2 * (Fintype.card I:ℝ)^2))
    (hs : (d:ℝ)*(Real.sqrt (Fintype.card I)*ε)^Fintype.card I < 1) :
    ∃ x : I → ℤ, (∃ u : I → ℤ, (∑ i, u i*x i) = 1) ∧
      ∀ j k, (∑ i, x i*H i j k) * (d:ℤ) = (∑ i, x i*a i)*(b j*c k) := by
  have hn : 0 < Fintype.card I := Fintype.card_pos
  obtain ⟨x,u,hxu,hx⟩ := grid_kernel (J := I × I) (fun i p => H i p.1 p.2)
    a (fun p => b p.1*c p.2) hd (by positivity : 0 < Real.sqrt (Fintype.card I)*ε)
    (by
      simp only [Fintype.sum_prod_type,Int.cast_mul,← mul_assoc]
      refine hf.trans_eq ?_
      rw [mul_pow,mul_pow (d:ℝ),Real.sq_sqrt (by positivity)]
      ring) hs
  exact ⟨x,⟨u,hxu⟩,fun j k => hx (j,k)⟩

/-- With sufficiently small energy, every supported numerator satisfies
N A = d modulo m. For every divisor q of both d and m, the whole
numerator multiplied by N is zero modulo q. -/
theorem addition_grid_residues (a b c : I → ℝ) (A G : I → I → I → ℤ)
    (E : I → I → I → ℝ) (hd : 0 < d) (he : 0 < ε)
    (ha : ∀ i j k, a i*b j*c k = (A i j k:ℝ)/d)
    (ht : ∀ i j k, a i*b j*c k + (m:ℝ)*G i j k + E i j k =
      if i+j=k then 1 else 0)
    (hE : (∑ i, ∑ j, ∑ k, E i j k ^ 2) ≤ ε^2 * (Fintype.card I:ℝ)^2)
    (hs : (d:ℝ)*(Real.sqrt (Fintype.card I)*ε)^Fintype.card I < 1) :
    (∀ i j, (m:ℤ) ∣ (d:ℤ) - (Fintype.card I:ℤ)*A i j (i+j)) ∧
    (∀ q : ℕ, q ∣ m → q ∣ d → ∀ i j k, (q:ℤ) ∣ (Fintype.card I:ℤ)*A i j k) := by
  obtain ⟨u,v,w,hw⟩ := integral_outer A (fun i => (d:ℝ)*a i) b c (by
    intro i j k
    rw [mul_assoc, mul_assoc,← mul_assoc (a i),ha,mul_div_cancel₀ _ (by positivity)])
  let H (i j k : I) : ℤ := (if i+j=k then 1 else 0) - m*G i j k
  have heq (i j k : I) :
      (d:ℝ)*(H i j k:ℝ) - (u i:ℝ)*v j*w k = (d:ℝ)*E i j k := by
    have hz : (u i:ℝ)*v j*w k = (d:ℝ)*(a i*b j*c k) := by
      rw [ha,mul_div_cancel₀ _ (by positivity),hw]
      push_cast
      rfl
    rw [hz,← mul_sub]
    congr 1
    simp only [H,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_mul,Int.cast_natCast]
    linarith only [ht i j k]
  have hf : (∑ i, ∑ j, ∑ k, ((d:ℝ)*(H i j k:ℝ) - (u i:ℝ)*v j*w k)^2) ≤
      (d:ℝ)^2 * (ε^2 * (Fintype.card I:ℝ)^2) := by
    simp only [heq,mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  obtain ⟨x,hx,hX⟩ := merge_kernel H u v w hd he hf hs
  obtain ⟨y,hy,hY⟩ := merge_kernel (fun j i k => H i j k) v u w hd he (by
    rw [Finset.sum_comm]
    simpa only [mul_comm (v _:ℝ) (u _:ℝ)] using hf) hs
  have hid (q : ℕ) (hm : q ∣ m) (i j k l r : I) :
      (x i:ZMod q)*y (l-i) = (x r:ZMod q)*y (l-r) ∧
      (d:ZMod q) * x (k-j) * y (l-i) =
        (A i j k:ZMod q) * Fintype.card I * x r * y (l-r) := by
    rw [hw]
    apply contraction_residue H u v w x y hd _ hX hY
    intro i j k
    have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd m q).mpr hm
    simp [H,hz]
  constructor
  · intro i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, Int.cast_mul,Int.cast_natCast]
    apply primitive_pair_cancel x y hx hy
    intro r s
    obtain ⟨hxy,h₁⟩ := hid m (dvd_refl m) i j (i+j) (s+r) r
    rw [add_sub_cancel_right] at hxy
    rw [add_sub_cancel_right,add_sub_cancel_right,mul_assoc (d:ZMod m),hxy,
      ← mul_assoc (d:ZMod m),mul_comm (A i j (i+j):ZMod m)] at h₁
    rw [sub_mul,sub_mul,sub_eq_zero]
    exact h₁
  · intro q hm hq i j k
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_mul,Int.cast_natCast]
    apply primitive_pair_cancel x y hx hy
    intro r s
    have hz := (hid q hm i j k (s+r) r).2
    rw [(ZMod.natCast_zmod_eq_zero_iff_dvd d q).mpr hq,zero_mul,zero_mul,
      add_sub_cancel_right, mul_comm (A i j k:ZMod q)] at hz
    exact hz.symm

end TongWorld.ArithmeticCuts
