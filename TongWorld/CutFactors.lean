import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairwise coprime factors on a prescribed scale

A common multiple of the modulus and all positive index differences
makes the factors pairwise coprime. Taking a ceiling after dividing the
target logarithm by the number of factors costs at most one bit per factor.
-/

namespace TongWorld.ArithmeticCuts

theorem cut_factors_add (s m t : ℕ) (hm : 2 ≤ m) (ht : 0 < t) :
    ∃ b : Fin s → ℕ, (∀ i, t ≤ b i ∧ b i ≤ t + (1+s)*(m * s.factorial) ∧
      0 < b i ∧ b i ≡ 1 [MOD m] ∧ Nat.Coprime m (b i)) ∧
      Pairwise (fun i j => Nat.Coprime (b i) (b j)) := by
  let P := m * s.factorial
  let u := t / P + 1
  let b (i : Fin s) := 1 + (u + i.val) * P
  have hP : 0 < P := Nat.mul_pos (by omega) (Nat.factorial_pos s)
  have hmP : m ∣ P := dvd_mul_right _ _
  have hcop (i : Fin s) : Nat.Coprime (b i) P :=
    ((Nat.coprime_add_mul_right_right P 1 (u + i.val)).mpr (Nat.coprime_one_right P)).symm
  refine ⟨b, fun i => ?_, ?_⟩
  · have hu : u * P = t / P * P + P := by simp [u, Nat.add_mul]
    have hlt : t < u * P := by
      rw [hu]
      have hh := Nat.div_add_mod t P
      have h' := Nat.mod_lt t hP
      rw [Nat.mul_comm] at hh
      omega
    have hlo : t ≤ b i := by
      unfold b
      rw [Nat.add_mul]
      omega
    have hup : b i ≤ t + (1+s) * P := by
      have h1 := Nat.div_mul_le_self t P
      have h2 := Nat.mul_le_mul_right P (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at h2
      rw [Nat.add_mul, Nat.one_mul]
      unfold b
      rw [Nat.add_mul]
      omega
    have heq : (u + i.val) * P ≡ 0 [MOD m] :=
      Nat.modEq_zero_iff_dvd.mpr (hmP.trans (dvd_mul_left _ _))
    exact ⟨hlo, hup, ht.trans_le hlo, by
      simpa only [Nat.add_zero] using (Nat.ModEq.refl 1).add heq,
      ((hcop i).of_dvd_right hmP).symm⟩
  · have ordered (i j : Fin s) (hij : i.val < j.val) : Nat.Coprime (b i) (b j) := by
      have hd : j.val - i.val ∣ P :=
        (Nat.dvd_factorial (Nat.sub_pos_of_lt hij) (by omega : j.val - i.val ≤ s)).trans
          (dvd_mul_left _ _)
      have he : b j = (j.val - i.val) * P + b i := by
        unfold b
        rw [show u + j.val = (j.val - i.val) + (u + i.val) by omega, Nat.add_mul]
        ring
      rw [he, Nat.coprime_add_self_right]
      exact ((hcop i).of_dvd_right hd).mul_right (hcop i)
    intro i j hij
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
    · exact ordered i j h
    · exact (ordered j i h).symm

theorem cut_factors (s m t : ℕ) (hm : 2 ≤ m) (ht : 0 < t) :
    ∃ b : Fin s → ℕ, (∀ i, t ≤ b i ∧ b i ≤ t * (1 + (1+s)*(m * s.factorial)) ∧
      0 < b i ∧ b i ≡ 1 [MOD m] ∧ Nat.Coprime m (b i)) ∧
      Pairwise (fun i j => Nat.Coprime (b i) (b j)) := by
  obtain ⟨b,hb,hpair⟩ := cut_factors_add s m t hm ht
  refine ⟨b, fun i => ?_, hpair⟩
  obtain ⟨hlo,hup,hrest⟩ := hb i
  refine ⟨hlo,hup.trans ?_,hrest⟩
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ ht) _

theorem cut_scale (R : ℕ) (hR : 0 < R) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ t : ℕ, 0 < t ∧ 1 / (t:ℝ)^R ≤ ε ∧
      (R:ℝ)*Real.log t ≤ Real.log ε⁻¹ + (R:ℝ)*Real.log 2 := by
  let x := Real.exp (Real.log ε⁻¹ / (R:ℝ))
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hx : 0 < x := Real.exp_pos _
  have hone : 1 ≤ x := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_nonneg ((one_le_inv₀ he).mpr hu)) hR'.le)
  let t := ⌈x⌉₊
  have ht : 0 < t := Nat.ceil_pos.mpr hx
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hxlog : (R:ℝ) * Real.log x = Real.log ε⁻¹ := by
    unfold x
    rw [Real.log_exp, mul_div_cancel₀ _ hR'.ne']
  refine ⟨t, ht, ?_, ?_⟩
  · rw [one_div, inv_le_comm₀ (pow_pos ht' _) he, ← Real.log_le_log_iff (inv_pos.mpr he)
      (pow_pos ht' _), Real.log_pow, ← hxlog]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (Nat.le_ceil _)) hR'.le
  · have htx : (t:ℝ) ≤ x * 2 := (Nat.ceil_lt_add_one hx.le).le.trans (by linarith)
    have h := mul_le_mul_of_nonneg_left (Real.log_le_log ht' htx) hR'.le
    rwa [Real.log_mul hx.ne' (by norm_num), mul_add, hxlog] at h

end TongWorld.ArithmeticCuts
