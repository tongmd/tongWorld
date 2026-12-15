import TongWorld.KleinGrid
import TongWorld.KleinParameter

/-! # A cubic grid for Klein addition with a prescribed period -/

namespace TongWorld.ArithmeticCuts

/-- For any odd modulus and positive period, one fixed inverse of four
works at every tolerance. Choosing the step divisible by twice the modulus
times the period makes all three denominator factors congruent to one. -/
theorem klein_explicit {m L : ℕ} (hm : 2 ≤ m) (ho : Odd m) (hL : 0 < L) :
    ∃ c : ℕ, 0 < c ∧ (m:ℤ) ∣ (c:ℤ)*4-1 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ T : ℕ, 2*m*L ∣ T ∧ 0 < T ∧ 6*(c:ℝ) ≤ (T:ℝ)*ε ∧
          let d := (T+1)*(2*T+1)*(3*T+1)
          MergeFeasible (fun i j : KleinLabel => i+j) m d ε ∧
          d ≡ 1 [MOD 2*m*L] ∧ Nat.Coprime d L ∧ (d:ℝ)*ε^3 ≤ C := by
  obtain ⟨c,hc,hinv⟩ := klein_inverse hm ho
  have hm' : 2 ≤ 2*m*L := le_trans (by omega : 2 ≤ 2*m) (Nat.le_mul_of_pos_right _ hL)
  obtain ⟨C,hC,hgrid⟩ := klein_parameter hm' hc hL
  refine ⟨c,hc,hinv,C,hC,fun ε he hu => ?_⟩
  obtain ⟨T,hT,ht,htp,hb,hcop,hbound⟩ := hgrid ε he hu
  have hmt : m ∣ T := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hT
  refine ⟨T,hT,htp,hb,klein_odd_grid hmt ht htp hinv he hb,?_,hcop,hbound⟩
  have hz := Nat.modEq_zero_iff_dvd.mpr hT
  simpa using ((hz.add_right 1).mul ((hz.mul_left 2).add_right 1)).mul
    ((hz.mul_left 3).add_right 1)

end TongWorld.ArithmeticCuts
