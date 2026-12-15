import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A cubic denominator bound for three nontrivial Klein characters -/

namespace TongWorld.ArithmeticCuts

/-- Taking the step divisible by the period makes all three factors
units modulo the period, independently of the tolerance. -/
theorem klein_parameter {m c L : ℕ} (hm : 2 ≤ m) (hc : 0 < c) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T : ℕ, m ∣ T ∧ Even T ∧ 0 < T ∧ 6*(c:ℝ) ≤ (T:ℝ)*ε ∧
        Nat.Coprime ((T+1)*(2*T+1)*(3*T+1)) L ∧
        (((T+1)*(2*T+1)*(3*T+1):ℕ):ℝ)*ε^3 ≤ C := by
  let B := 2*m*L
  have hB : 0 < B := by unfold B; positivity
  let U := (B:ℝ)*(6*(c:ℝ)+1)
  have hU : 0 < U := by unfold U; positivity
  refine ⟨(U+1)*(2*U+1)*(3*U+1),by positivity,fun ε he hu => ?_⟩
  let k := ⌈6*(c:ℝ)/ε⌉₊
  let T := B*k
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hmT : m ∣ T := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hLT : L ∣ T := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ht : Even T := even_iff_two_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have hlo : 6*(c:ℝ)/ε ≤ T :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left k hB))
  refine ⟨T,hmT,ht,Nat.mul_pos hB hk,(div_le_iff₀ he).mp hlo,?_,?_⟩
  · apply Nat.Coprime.of_dvd_right hLT
    simp [Nat.coprime_mul_iff_left]
  have hhi := mul_lt_mul_of_pos_right (show (k:ℝ) < 6*(c:ℝ)/ε+1 from
    Nat.ceil_lt_add_one (by positivity)) he
  rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul] at hhi
  have htu : (T:ℝ)*ε ≤ U := by
    unfold T U
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hhi.le.trans (add_le_add_left hu _)) (by positivity)
  push_cast
  calc
    _ = ((T:ℝ)*ε+ε)*(2*((T:ℝ)*ε)+ε)*(3*((T:ℝ)*ε)+ε) := by ring
    _ ≤ _ := by gcongr

end TongWorld.ArithmeticCuts
