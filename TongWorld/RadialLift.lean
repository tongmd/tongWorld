import TongWorld.RadialCycle
import TongWorld.CycleSequence
import TongWorld.MultiGrowth

/-! # Quadratic recurrences on every odd cycle -/

namespace TongWorld.ArithmeticCuts

variable {m r t : ℕ}

/-- The two-product construction uses a symmetric numerator. Its
recurrence has one defect, a multiple of m times the grid. -/
theorem radial_lift (hr : 0 < r) (hm : 2 ≤ m) (ht : 0 < t) :
    MultiFeasible (fun i j : ZMod (2*r+1) => i+j) m 2 (radialDen (m*t) r)
      ((↑(2*r+1:ℕ):ℝ)/t) := by
  let d := radialDen (m*t) r
  let u := m*t
  let f (k : ℕ) := (d:ℤ)*cycleSpike (2*r+1) k - (radialCycle u r k:ℤ)
  let c (i : Fin 2) := if i=0 then (-1:ℤ) else u+2
  refine cycle_sequence hm (radial_size _ _).1 (by decide : 0 < 2) f c ?_ ?_
  · intro F k
    have hF (i : ℕ) : F i = (radialCycle u r i:ℤ) := sub_sub_cancel _ _
    have h : (radialCycle u r (k+2):ℤ) + radialCycle u r k +
        (if k % (2*r+1) = 2*r then (u:ℤ)*d else 0) =
        ((u:ℤ)+2)*radialCycle u r (k+1) := by
      exact_mod_cast radial_recurrence hr u k
    rw [Int.modEq_iff_dvd,Fin.sum_univ_two]
    simp only [c,if_true,if_false,one_ne_zero,Fin.val_zero,Fin.val_one,add_zero,hF]
    refine ⟨if k % (2*r+1) = 2*r then (t:ℤ) else 0,?_⟩
    change _ = (↑(m*d:ℕ):ℤ)*_
    unfold u at *
    push_cast at h ⊢
    split_ifs at h ⊢ <;> linear_combination -h
  · intro k _
    have h : t*Int.natAbs (f k) ≤ d := by
      simpa only [f,cycleSpike,ZMod.natCast_zmod_eq_zero_iff_dvd,← Nat.dvd_iff_mod_eq_zero,
        d,u] using radial_error hr hm t k
    have h' : (t:ℝ)*|(f k:ℝ)| ≤ (d:ℝ) := by
      rw [← Int.cast_abs,← Int.cast_natAbs]
      exact_mod_cast h
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ (t:ℝ),mul_left_comm,
      mul_comm (↑(radialDen (m*t) r):ℝ)]
    exact mul_le_mul_of_nonneg_left h' (by positivity)

/-- At order 2r+1 the unrestricted two-product denominator has an
upper bound of order ε^(-r) for every modulus. -/
theorem radial_upper (hr : 0 < r) (hm : 2 ≤ m) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ d : ℕ, d ≤ C*t^r ∧ MultiFeasible (fun i j : ZMod (2*r+1) => i+j)
        m 2 d (B/(t:ℝ)^1) := by
  refine ⟨(m+3)^r,↑(2*r+1:ℕ),by exact_mod_cast (show 1 ≤ 2*r+1 by omega),
    fun t ht => ⟨_,?_,by rw [pow_one]; exact radial_lift hr hm ht⟩⟩
  rw [← mul_pow]
  refine (radial_size _ _).2.trans (Nat.pow_le_pow_left ?_ r)
  rw [add_mul]
  omega

end TongWorld.ArithmeticCuts
