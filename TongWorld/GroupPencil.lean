import TongWorld.ShiftPencil
import TongWorld.SingularPencil
import TongWorld.PrimePeriod

/-! # When the group order and modulus have a common prime

A putative short product forces a recurrence on every mode. In residue
characteristic dividing the order, the recurrence forces a period shared
by all modes. The translated scalar product must then vanish.
-/

namespace TongWorld.ArithmeticCuts
variable {I : Type*} [AddCommGroup I] [Fintype I] [DecidableEq I]
    {p d : ℕ} [Fact p.Prime] {ε : ℝ}

private theorem group_recurrence
    (hd : 0 < d) (hdp : (d : ZMod p) ≠ 0) (he : 0 ≤ ε)
    (T : I → I → I → ℤ) (a b c : I → ℤ)
    (ht : ∀ x y z, (T x y z : ZMod p) = if x+y+z=0 then 1 else 0)
    (hf : ∀ x y z, |(d:ℝ)*(T x y z:ℝ) - (a x:ℝ)*b y*c z| ≤ (d:ℝ)*ε*Fintype.card I)
    (hsmall : (d:ℝ)*((Fintype.card I:ℝ)*((1+(p:ℝ))*ε*Fintype.card I))^Fintype.card I < 1) :
    (∀ x, (a x:ZMod p) ≠ 0) ∧
      (∀ x t, (a (x+t):ZMod p)*a (x-t) = (a x:ZMod p)^2) ∧
      (∑ i, (b i:ZMod p)*c (-i)) ≠ 0 := by
  apply slice_recurrence (fun x => a x) (fun i => b i) (fun j => c j) hdp
  intro x t
  let U (w : I) : Matrix I I ℤ := Matrix.of fun i j => T w i (-(x+j))
  let F (w : I) : Matrix I I ℤ := Matrix.of fun i j =>
    (d:ℤ)*U w i j - a w*b i*c (-(x+j))
  have herr (w i j : I) : |(F w i j:ℝ)| ≤ (d:ℝ)*ε*Fintype.card I := by
    simpa only [F,U,Matrix.of_apply,Int.cast_sub,Int.cast_natCast,Int.cast_mul]
      using hf w i (-(x+j))
  obtain ⟨hF,hG⟩ := singular_pencil (F x) (F (x+t)) (U x) (U (x+t)) b
    (fun j => c (-(x+j))) (a x) (a (x+t)) Fintype.card_pos hd he
    (fun _ _ => rfl) (fun _ _ => rfl) (herr x) (herr (x+t)) hsmall
  refine shift_pencil (F x) (F (x+t)) (fun w => a w) (fun i => b i)
    (fun j => c j) x t hdp ?_ ?_ hF hG
  · intro i j
    simp only [F,U,Matrix.of_apply,Int.cast_sub,Int.cast_natCast,Int.cast_mul,ht,
      add_neg_eq_zero,add_right_inj,mul_ite,mul_one,mul_zero]
  · intro i j
    have hiff : x+t+i+ -(x+j)=0 ↔ i+t=j := by
      rw [add_neg_eq_zero,add_assoc,add_right_inj,add_comm t]
    simp only [F,U,Matrix.of_apply,Int.cast_sub,Int.cast_natCast,Int.cast_mul,ht,hiff,
      mul_ite,mul_one,mul_zero]

/-- A denominator invertible at a prime dividing the group order
cannot attain the one-slice exponent. This only assumes that T
reduces modulo p to the indicator of the zero-sum triples. -/
theorem group_pencil_bound (hp : p ∣ Fintype.card I)
    (hd : 0 < d) (hdp : ¬p ∣ d) (he : 0 ≤ ε)
    (T : I → I → I → ℤ) (a b c : I → ℤ)
    (ht : ∀ x y z, (T x y z : ZMod p) = if x+y+z=0 then 1 else 0)
    (hf : ∀ x y z, |(d:ℝ)*(T x y z:ℝ) - (a x:ℝ)*b y*c z| ≤ (d:ℝ)*ε*Fintype.card I) :
    1 ≤ (d:ℝ)*((Fintype.card I:ℝ)*((1+(p:ℝ))*ε*Fintype.card I))^Fintype.card I := by
  by_contra! hsmall
  have hd' : (d:ZMod p) ≠ 0 := mt (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hdp
  obtain ⟨_,_,hs⟩ := group_recurrence hd hd' he T a b c ht hf hsmall
  obtain ⟨hb,rb,_⟩ := group_recurrence hd hd' he (fun x y z => T y x z) b a c
    (by intro x y z; rw [ht,add_comm y]) (by
      intro x y z
      simpa only [mul_comm (a y:ℝ) (b x:ℝ)] using hf y x z) hsmall
  obtain ⟨hc,rc,_⟩ := group_recurrence hd hd' he (fun x y z => T y z x) c a b
    (by intro x y z; rw [ht,add_comm (y+z),add_assoc]) (by
      intro x y z
      simpa only [mul_comm ((a y:ℝ)*b z) (c x:ℝ),mul_assoc] using hf y z x) hsmall
  apply hs
  refine prime_period_zero hp (fun i => b i) (fun i => c (-i)) hb (fun x => hc _) rb ?_
  intro x t
  dsimp only
  rw [show -(x+t) = -x + -t by abel,show -(x-t) = -x - -t by abel]
  exact rc _ _

end TongWorld.ArithmeticCuts
