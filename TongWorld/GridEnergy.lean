import TongWorld.MergePrecision
import Mathlib.Tactic.LinearCombination

/-! # Integral feasibility at reciprocal tolerances -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [Fintype I] [DecidableEq I] {m d t : ℕ}

/-- Feasibility expressed solely by an integral outer product, a congruence,
and an integer bound on the squared residual. -/
def GridEnergy (D : I → I → I) (m d t : ℕ) : Prop :=
  ∃ a b c : I → ℤ, ∃ F : I → I → I → ℤ,
    (∀ i j k, ((m*d:ℕ):ℤ) ∣ (if D i j = k then (d:ℤ) else 0) -
      a i*b j*c k - F i j k) ∧
    (t:ℤ)^2*(∑ i, ∑ j, ∑ k, F i j k ^ 2) ≤ (d:ℤ)^2*(Fintype.card I:ℤ)^2

omit [DecidableEq I] in
private theorem grid_energy_scale (F : I → I → I → ℤ) (hd : 0 < d) (ht : 0 < t) :
    (∑ i, ∑ j, ∑ k, ((F i j k:ℝ)/d)^2) ≤ (1/(t:ℝ))^2*(Fintype.card I:ℝ)^2 ↔
    (t:ℤ)^2*(∑ i, ∑ j, ∑ k, F i j k ^ 2) ≤ (d:ℤ)^2*(Fintype.card I:ℤ)^2 := by
  rw [← Int.cast_le (R := ℝ)]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_sum,
    div_pow,← Finset.sum_div,one_pow]
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm _ ((t:ℝ)^2),mul_comm _ ((d:ℝ)^2)]

private theorem grid_energy_entry (hd : 0 < d) (P : Prop) [Decidable P] (A G F : ℤ)
    (h : (if P then (d:ℤ) else 0) - A - F = ((m*d:ℕ):ℤ)*G) :
    (A:ℝ)/d + (m:ℝ)*G + (F:ℝ)/d = if P then 1 else 0 := by
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  simp only [Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_natCast,Int.cast_mul,
    Nat.cast_mul] at h'
  apply mul_right_cancel₀ (by positivity : (d:ℝ) ≠ 0)
  rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity),
    ite_mul,one_mul,zero_mul]
  linear_combination -h'

/-- Clearing the denominator and the tolerance gives an equivalent
integer problem without imposing any normalization on the three factors. -/
theorem grid_energy_iff (D : I → I → I) (hd : 0 < d) (ht : 0 < t) :
    MergeFeasible D m d (1/(t:ℝ)) ↔ GridEnergy D m d t := by
  constructor
  · rintro ⟨_,a,b,c,A,G,E,ha,hg,hE⟩
    obtain ⟨u,v,w,hw⟩ := integral_outer A (fun i => (d:ℝ)*a i) b c (by
      intro i j k
      rw [mul_assoc,mul_assoc,← mul_assoc (a i),ha,mul_div_cancel₀ _ (by positivity)])
    let F (i j k : I) : ℤ := (if D i j = k then (d:ℤ) else 0) -
      A i j k - ((m*d:ℕ):ℤ)*G i j k
    have hF (i j k : I) : (if D i j = k then (d:ℤ) else 0) - A i j k - F i j k =
        ((m*d:ℕ):ℤ)*G i j k := sub_sub_cancel _ _
    refine ⟨u,v,w,F,fun i j k => ⟨G i j k,by rw [← hw,hF]⟩,?_⟩
    have he (i j k : I) : (F i j k:ℝ)/d = E i j k := by
      have h := grid_energy_entry hd _ _ _ _ (hF i j k)
      rw [← ha] at h
      exact add_left_cancel (h.trans (hg i j k).symm)
    apply (grid_energy_scale F hd ht).mp
    simpa only [he] using hE
  · rintro ⟨a,b,c,F,h,hE⟩
    choose G hg using h
    let A := fun i j k => a i*b j*c k
    have ha (i j k : I) : ((a i:ℝ)/d)*b j*c k = (A i j k:ℝ)/d := by
      simp only [A,Int.cast_mul,div_mul_eq_mul_div]
    refine ⟨hd,fun i => (a i:ℝ)/d,fun j => b j,fun k => c k,A,G,
      fun i j k => (F i j k:ℝ)/d,ha,?_,(grid_energy_scale F hd ht).mpr hE⟩
    intro i j k
    rw [ha]
    exact grid_energy_entry hd _ _ _ _ (hg i j k)

end TongWorld.ArithmeticCuts
