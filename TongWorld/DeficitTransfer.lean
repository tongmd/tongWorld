import TongWorld.ResidueCP
import TongWorld.MultiMerge

/-! # A residue lift with one uniform error on each output fiber -/

namespace TongWorld.ArithmeticCuts

variable {X Y : Type*} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Y]

/-- Each input pair has exactly |Y| outputs with the prescribed first coordinate. -/
theorem deficit_energy (d : ℕ) :
    (∑ x : X × Y, ∑ y : X × Y, ∑ z : X × Y,
      ((if x.1+y.1=z.1 then (1:ℝ) else 0) / d)^2) =
    (Fintype.card X:ℝ)^2 * (Fintype.card Y:ℝ)^3 / (d:ℝ)^2 := by
  have hz (x y : X × Y) :
      (∑ z : X × Y, ((if x.1+y.1=z.1 then (1:ℝ) else 0) / d)^2) =
      (Fintype.card Y:ℝ) * (1 / (d:ℝ))^2 := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single (x.1+y.1)]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  simp only [hz,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  ring

variable [DecidableEq Y] [AddCommGroup Y] {R m d : ℕ} {ε : ℝ}

/-- A residue lift of d times the full table minus the first-coordinate table
gives a feasible sum. No identity for the carry function is needed. -/
theorem deficit_transfer (p : X → X → Y) (hd : 0 < d)
    (he : (Fintype.card Y:ℝ) ≤ ((d:ℝ)*ε)^2)
    (h : ResidueCP (m*d) R (fun x y z : X × Y =>
      (if (x.1+y.1,x.2+y.2+p x.1 y.1) = z then (d:ℤ) else 0) -
      (if x.1+y.1=z.1 then 1 else 0))) :
    MultiFeasible (fun x y : X × Y => (x.1+y.1,x.2+y.2+p x.1 y.1)) m R d ε := by
  obtain ⟨a,b,c,U,hu,hU⟩ := h
  choose G hG using fun x y z => (hU x y z).dvd
  let E (x y z : X × Y) := (if x.1+y.1=z.1 then (1:ℝ) else 0) / d
  let c' (l : Fin R) (z : X × Y) := c l z / d
  have hs (x y z : X × Y) :
      (∑ l, a l x * b l y * c' l z) = (U x y z:ℝ)/d := by
    simp only [c',← mul_div_assoc,← Finset.sum_div,hu]
  refine ⟨hd,a,b,c',U,G,E,hs,fun x y z => ?_,?_⟩
  · have h' := congrArg (Int.cast : ℤ → ℝ) (hG x y z)
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,apply_ite Int.cast,
      Int.cast_one,Int.cast_zero] at h'
    rw [hs]
    unfold E
    have hd' : (d:ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hd'
    rw [add_mul,add_mul,div_mul_cancel₀ _ hd',div_mul_cancel₀ _ hd',ite_mul,one_mul,zero_mul]
    linear_combination -h'
  · unfold E
    rw [deficit_energy,Fintype.card_prod,Nat.cast_mul,div_le_iff₀ (by positivity)]
    calc
      _ = ((Fintype.card X:ℝ)*Fintype.card Y)^2 * Fintype.card Y := by ring
      _ ≤ ((Fintype.card X:ℝ)*Fintype.card Y)^2 * ((d:ℝ)*ε)^2 :=
        mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = _ := by ring

end TongWorld.ArithmeticCuts
