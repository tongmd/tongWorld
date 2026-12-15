import TongWorld.MergePrecision

/-! # Lower bounds for exact record merges with and without coprimality -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {I H : Type*} [Fintype I] [DecidableEq I] [Group H] [MulAction H I]
    {m d : ℕ} {ε : ℝ} (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)

include ht hD in
/-- Every feasible rational product pays for the dimension lost on a Latin slice. -/
theorem record_lower (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (he : 0 < ε) (hu : ε ≤ 1/3) (hf : MergeFeasible D m d ε) :
    (1:ℝ)/2 ≤ (d:ℝ)*ε^(Fintype.card I-1) := by
  obtain ⟨hd,a,b,c,A,G,E,ha,h,hE⟩ := hf
  have hlog := rank_one_tolerance_lower hn (exact_latin o ht hD) hm hd a b c A G E ha
    (fun i j k => by rw [h]; by_cases hij : D i j = k <;> simp [hij])
    he (by linarith only [hu]) hE
  rw [Real.log_inv] at hlog
  have htwo : 1/2 ≤ Real.log 2 := by
    have h₀ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h₀
    linarith only [h₀]
  rw [← Real.log_le_log_iff (by norm_num) (by positivity),
    Real.log_div (by norm_num) (by norm_num),Real.log_one,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card I), Nat.cast_one]
  linarith only [hlog,htwo]

include ht hD in
/-- A common prime of the record count and the modulus forces the
additional power of inverse tolerance for a coprime denominator. -/
theorem record_coprime_lower (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (he : 0 < ε) (hnm : ¬ Nat.Coprime (Fintype.card I) m)
    (hc : Nat.Coprime d m) (hf : MergeFeasible D m d ε) :
    1 / (((m:ℝ)+1)*(Fintype.card I:ℝ)^2)^Fintype.card I ≤ (d:ℝ)*ε^Fintype.card I := by
  obtain ⟨p,hp,hpN,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnm
  have hpd : ¬ p ∣ d := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpm hc.symm)
  have hl := record_pencil_lower o D ht hD hp hpN hpm hpd he.le hf
  have hi : 0 < Fintype.card I := by omega
  have hpm' : (p:ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hpm)
  rw [div_le_iff₀ (by positivity),mul_assoc,← mul_pow]
  refine hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
    (by positivity))
  calc
    _ ≤ (Fintype.card I:ℝ)*((1+(m:ℝ))*ε*Fintype.card I) := by gcongr
    _ = _ := by ring

end TongWorld.ArithmeticCuts
