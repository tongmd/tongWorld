import TongWorld.CoordinateGap
import TongWorld.RootSurplus

/-! # Unbounded ratios of minimum denominators at arbitrarily small tolerances -/

namespace TongWorld.ArithmeticCuts

/-- Large prime divisors supply both precision and denominator separation. -/
theorem ratio_parameters (M N : ℕ) :
    ∃ p d : ℕ, Nat.Prime p ∧ N < d ∧ 5 ≤ d ∧ (p:ℤ) ∣ (d:ℤ)^2+1 ∧
      2*d ≤ p ∧ M*d ≤ p/2 ∧ (N:ℝ)*rootTolerance d < 1 := by
  let C := 2*M+N+5
  obtain ⟨d,p,hd,hp,hroot,hratio⟩ := root_prime_ratio C
  have hdC : C ≤ d := by
    have hle := Nat.le_of_dvd (by positivity) hroot
    by_contra! h
    have h' := Nat.mul_le_mul_right d (show d+1 ≤ C from h)
    rw [Nat.add_mul,one_mul,← sq] at h'
    omega
  have hN : N < d := by unfold C at hdC; omega
  have hd5 : 5 ≤ d := by unfold C at hdC; omega
  have hhalf : 2*d ≤ p := (Nat.mul_le_mul_right d (by unfold C; omega : 2 ≤ C)).trans hratio.le
  have hratio' : M*d ≤ p/2 := by
    have hc := Nat.mul_le_mul_right d (show 2*M ≤ C by unfold C; omega)
    rw [mul_assoc] at hc
    omega
  have hdiv : (p:ℤ) ∣ (d:ℤ)^2+1 := by exact_mod_cast hroot
  refine ⟨p,d,hp,hN,hd5,hdiv,hhalf,hratio',?_⟩
  have hs : Real.sqrt (2/3) ≤ 1 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  unfold rootTolerance
  rw [← mul_div_assoc,div_lt_one (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) hs).trans_lt (Nat.cast_lt.mpr hN)

/-- Simultaneously force a large multiplier and a small positive tolerance.
For each instance, both denominator conventions give the same three minima. -/
theorem unbounded_coordinate_ratio (M N : ℕ) :
    ∃ p d : ℕ, Nat.Prime p ∧ N < d ∧ 5 ≤ d ∧ (p:ℤ) ∣ (d:ℤ)^2+1 ∧
      let K := (d^2-1)/2
      let T := coordinateTensor K
      let ε := rootTolerance d
      let a := manyBudget p 1 (3*K) ε
      let R := 3*K-1
      3 ≤ K ∧ 0 < ε ∧ (N:ℝ)*ε < 1 ∧ M*d < a ∧ ∀ restrict : Bool,
        tensorMinimum T (coordinateConstraints K R) p ε restrict = d ∧
        tensorMinimum T (CPBound R) p ε restrict = a ∧
        tensorMinimum T (EveryCut R) p ε restrict = a := by
  obtain ⟨p,d,hp,hN,hd5,hdiv,hhalf,hratio',he⟩ := ratio_parameters M N
  obtain ⟨hk,hk',hprev,hall⟩ := root_window_parameters hd5 hdiv
  have h r := coordinate_gap hp hd5 hhalf hdiv hk hk' hprev hall r
  refine ⟨p,d,hp,hN,hd5,hdiv,hk,(h false).1,he,
    lt_of_le_of_lt hratio' (h false).2.2.1,fun r => ⟨(h r).2.1,(h r).2.2.2⟩⟩

end TongWorld.ArithmeticCuts
