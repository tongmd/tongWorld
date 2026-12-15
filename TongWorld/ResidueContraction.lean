import TongWorld.MergePrecision
import Mathlib.Tactic.Abel

/-! # Two common kernels give identities over the full residue ring -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [Fintype I]

/-- No field assumption is needed. Two integral vectors each generating the
unit ideal detect a scalar over any commutative ring. -/
theorem primitive_pair_cancel {R : Type*} [CommRing R]
    (x y : I → ℤ) (hx : ∃ u : I → ℤ, (∑ i, u i*x i) = 1)
    (hy : ∃ v : I → ℤ, (∑ j, v j*y j) = 1) {s : R}
    (hs : ∀ i j, s * (x i:R) * (y j:R) = 0) : s = 0 := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have h₁ : (∑ i, (u i:R) * x i) = 1 := by simpa using congrArg (Int.cast (R := R)) hu
  have h₂ : (∑ j, (v j:R) * y j) = 1 := by simpa using congrArg (Int.cast (R := R)) hv
  calc
    s = s * (∑ i, (u i:R)*x i) * (∑ j, (v j:R)*y j) := by rw [h₁,h₂,mul_one,mul_one]
    _ = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i _
      linear_combination (u i:R) * (v j:R) * hs i j

variable [AddCommGroup I] [DecidableEq I] {m d : ℕ}

private theorem kernel_residue (H : I → I → I → ℤ) (x : I → ℤ)
    (hh : ∀ i j k, (H i j k : ZMod m) = if i+j=k then 1 else 0) (j k : I) :
    ((∑ i, x i*H i j k : ℤ) : ZMod m) = x (k-j) := by
  simp [Int.cast_sum,hh,← eq_sub_iff_add_eq]

/-- The two contractions have the same last factor over the integers.
This gives the mixed identity without dividing in the residue ring. -/
theorem contraction_residue (H : I → I → I → ℤ) (a b c x y : I → ℤ)
    (hd : 0 < d) (hh : ∀ i j k, (H i j k : ZMod m) = if i+j=k then 1 else 0)
    (hx : ∀ j k, (∑ i, x i*H i j k) * (d:ℤ) = (∑ i, x i*a i)*(b j*c k))
    (hy : ∀ i k, (∑ j, y j*H i j k) * (d:ℤ) = (∑ j, y j*b j)*(a i*c k))
    (i j k l r : I) :
    (x i:ZMod m)*y (l-i) = (x r:ZMod m)*y (l-r) ∧
    (d:ZMod m) * x (k-j) * y (l-i) =
      ((a i*b j*c k:ℤ):ZMod m) * Fintype.card I * x r * y (l-r) := by
  let X := fun j k => ∑ i, x i*H i j k
  let Y := fun i k => ∑ j, y j*H i j k
  have hX (j k : I) : (X j k : ZMod m) = x (k-j) := kernel_residue H x hh j k
  have hY (i k : I) : (Y i k : ZMod m) = y (k-i) :=
    kernel_residue (fun j i k => H i j k) y (fun j i k => by rw [hh,add_comm]) i k
  have cross (j k i l : I) : X j k * Y i l = X j l * Y i k := by
    apply mul_right_cancel₀ (show (d:ℤ)*d ≠ 0 by positivity)
    unfold X Y
    rw [mul_mul_mul_comm, hx, hy, mul_mul_mul_comm (∑ i, x i*H i j l), hx, hy]
    ring
  have hconst (u : I) : (x u:ZMod m) * Y u l = (x r:ZMod m) * y (l-r) := by
    have hz := congrArg (Int.cast (R := ZMod m)) (cross 0 u (u+r-l) r)
    simp only [Int.cast_mul,hX,hY,sub_zero,show r-(u+r-l)=l-u by abel,
      show u-(u+r-l)=l-r by abel] at hz
    rw [hY]
    exact hz
  refine ⟨by simpa only [hY] using hconst i, ?_⟩
  have hid : (d:ℤ)*X j k*Y i l = a i*b j*c k*(∑ u, x u*Y u l) := by
    rw [mul_comm (d:ℤ),show X j k * (d:ℤ) = _ from hx j k, Finset.sum_mul,
      Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    apply mul_right_cancel₀ (show (d:ℤ) ≠ 0 by positivity)
    unfold Y
    rw [mul_assoc _ (∑ j, y j*H i j l),hy,mul_assoc _ (x u * _),
      mul_assoc (x u) (∑ j, y j * H u j l),hy]
    ring
  have hz := congrArg (Int.cast (R := ZMod m)) hid
  simp only [Int.cast_mul,Int.cast_natCast,hX,hY] at hz
  have hs : ((∑ u, x u*Y u l:ℤ) : ZMod m) =
      Fintype.card I * ((x r:ZMod m)*y (l-r)) := by
    simp only [Int.cast_sum, Int.cast_mul,hconst,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [hs] at hz
  simpa only [Int.cast_mul,mul_assoc] using hz

end TongWorld.ArithmeticCuts
