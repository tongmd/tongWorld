import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the scale of a deformed addition table -/

namespace TongWorld.ArithmeticCuts

theorem deformation_scale {K : ℤ} {N L : ℕ} (hK : 0 < K) (hN : 0 < N) (hL : 0 < L)
    {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ t : ℕ, 0 < t ∧ L ∣ t ∧ K ≤ (t:ℤ) ∧
      (N:ℝ)*K ≤ (t:ℝ)*ε ∧ (t:ℝ)*ε ≤ L*((N:ℝ)*K+1) := by
  let C := (N:ℝ)*K
  have hc : 0 < C := by unfold C; positivity
  let a := ⌈C/ε⌉₊
  have ha : 0 < a := Nat.ceil_pos.mpr (by positivity)
  have h : C/ε ≤ (L*a:ℕ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hL))
  have hb := (div_le_iff₀ he).mp h
  refine ⟨L*a,Nat.mul_pos hL ha,dvd_mul_right _ _,?_,hb,?_⟩
  · have hk : (K:ℝ) ≤ C := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hN)
    have ht := hk.trans (hb.trans (mul_le_of_le_one_right (by positivity) hu))
    exact_mod_cast ht
  · have hhi := mul_lt_mul_of_pos_right (show (a:ℝ) < C/ε+1 from
      Nat.ceil_lt_add_one (by positivity)) he
    rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul] at hhi
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hhi.le.trans (add_le_add_left hu _)) (by positivity)

theorem deformation_fraction {K D x : ℤ} {t b N : ℕ} {ε : ℝ}
    (hd : D ≠ 0) (ht : 0 < t) (hb : 0 < b) (he : 0 < ε)
    (hk : (N:ℝ)*K ≤ (t:ℝ)*ε) (h : (t:ℤ)*|(b:ℤ)*x-D| ≤ K*|D|) :
    (N:ℝ)*|(x:ℝ)/D - (1:ℝ)/b| ≤ ε := by
  have hd' : (D:ℝ) ≠ 0 := by exact_mod_cast hd
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have heq : (x:ℝ)/D - (1:ℝ)/b = ((b:ℝ)*x-D)/((b:ℝ)*D) := by
    field_simp
    ring
  rw [heq,abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ) < b),← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  have h' : (t:ℝ)*|(b:ℝ)*x-D| ≤ (K:ℝ)*|(D:ℝ)| := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ ht'
  calc
    _ = (N:ℝ)*((t:ℝ)*|(b:ℝ)*x-D|) := by ring
    _ ≤ (N:ℝ)*((K:ℝ)*|(D:ℝ)|) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = (N:ℝ)*K*|(D:ℝ)| := by ring
    _ ≤ (t:ℝ)*ε*|(D:ℝ)| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    _ ≤ (t:ℝ)*ε*|(D:ℝ)| * b := le_mul_of_one_le_right (by positivity) hb'
    _ = _ := by ring

end TongWorld.ArithmeticCuts
