import TongWorld.BinaryOddLower

/-! # The remaining corner of a binary residual -/

namespace TongWorld.ArithmeticCuts

/-- Two residuals of square d on a diagonal cannot have zero residuals
at the other two vertices of their face. Otherwise the zero determinant
would imply that a multiple of a square root of d is a unit. -/
private theorem binary_corner_obstruction {d x y P Q R S : ℤ} (hd : 1 < d)
    (hx : x^2 = d) (hy : y^2 = d)
    (h : (d*P-x)*(d*Q-y) = (d*R)*(d*S)) : False := by
  let K := P*y + Q*x + d*(R*S-P*Q)
  have hxy : x*y = d*K := by
    unfold K
    linear_combination h
  have hunit : K^2 = 1 := by
    apply mul_left_cancel₀ (show d^2 ≠ 0 from pow_ne_zero _ (by omega))
    rw [mul_one, ← mul_pow, ← hxy, mul_pow, hx, hy, sq]
  have hyx : x ∣ y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hx.symm) with h|h <;> simp [h]
  have hdiv : x ∣ K := by
    have hxd : x ∣ d := hx ▸ dvd_pow_self x (by decide : 2 ≠ 0)
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hyx _) (dvd_mul_left _ _))
      (dvd_mul_of_dvd_left hxd _)
  have hd1 := pow_dvd_pow_of_dvd hdiv 2
  rw [hx,hunit] at hd1
  exact (not_le_of_gt hd) (Int.le_of_dvd (by decide) hd1)

/-- The occupied residuals opposite the origin have common square d.
For a coprime grid one signed square root is one modulo m, and the
opposite corner contributes at least m² to the integral energy. -/
theorem binary_corner {m d : ℕ} (hd : 1 < d) (hc : Nat.Coprime d m)
    (F G : BinaryEntry → ℤ) (a b c : Fin 2 → ℤ)
    (h : ∀ i j k, (d:ℤ)*((if i+j=k then 1 else 0) - (m:ℤ)*G (i,j,k)) - F (i,j,k)
      = a i*b j*c k)
    (h0 : F (0,0,0)=0) (hi : F (1,0,0)=0) (hj : F (0,1,0)=0) (hk : F (0,0,1)=0)
    (hx : F (0,1,1)^2 = d) (hy : F (1,0,1)^2 = d) (hz : F (1,1,0)^2 = d) :
    ∃ t : ℤ, t^2=(d:ℤ) ∧ t ≡ 1 [ZMOD (m:ℤ)] ∧ (m:ℤ)^2 ≤ F (1,1,1)^2 := by
  have hne : F (1,1,1) ≠ 0 := by
    intro hw
    have hdet : (a 0*b 1*c 1)*(a 1*b 0*c 1) = (a 0*b 0*c 1)*(a 1*b 1*c 1) := by ring
    rw [← h,← h,← h,← h,hk,hw,sub_zero,sub_zero] at hdet
    exact binary_corner_obstruction (by omega) hx hy hdet
  let A (i j k : Fin 2) := (a i : ZMod m)*b j*c k
  have hA (i j k : Fin 2) :
      A i j k = (d:ZMod m)*(if i+j=k then 1 else 0) - (F (i,j,k):ZMod m) := by
    have he := congrArg (Int.cast : ℤ → ZMod m) (h i j k).symm
    simpa only [A,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ite,Int.cast_zero,
      Int.cast_one,ZMod.natCast_self,zero_mul,sub_zero] using he
  have hun : IsUnit (d : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hc
  have hunit : IsUnit (A 0 0 0) := by
    rw [hA,if_pos (by decide),mul_one,h0,Int.cast_zero,sub_zero]
    exact hun
  have hi' : A 1 0 0 = 0 := by
    rw [hA,if_neg (by decide),mul_zero,hi,Int.cast_zero,sub_zero]
  have hj' : A 0 1 0 = 0 := by
    rw [hA,if_neg (by decide),mul_zero,hj,Int.cast_zero,sub_zero]
  have hw : A 1 1 1 = 0 := by
    apply hunit.mul_left_cancel
    calc
      _ = A 1 0 0 * A 0 1 1 := by unfold A; ring
      _ = _ := by rw [hi',zero_mul,mul_zero]
  have ht : A 1 1 0 = 0 := by
    apply hunit.mul_left_cancel
    calc
      _ = A 1 0 0 * A 0 1 0 := by unfold A; ring
      _ = _ := by rw [hi',hj',zero_mul,mul_zero]
  have ht' : (F (1,1,0) : ZMod m) = d := by
    rw [hA,if_pos (by decide),mul_one,sub_eq_zero] at ht
    exact ht.symm
  have hm : (m:ℤ) ∣ F (1,1,1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [hA] using hw
  refine ⟨F (1,1,0),hz,?_,?_⟩
  · apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [Int.cast_one]
    apply hun.mul_left_cancel
    have he := congrArg (Int.cast : ℤ → ZMod m) hz
    rw [Int.cast_pow,Int.cast_natCast,ht',sq] at he
    rw [ht',mul_one,he]
  · exact Int.le_of_dvd (sq_pos_of_ne_zero hne) (pow_dvd_pow_of_dvd hm 2)

end TongWorld.ArithmeticCuts
