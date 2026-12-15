import TongWorld.BlockAbelian

/-! # The spacing exponent for fixed lifts on finite abelian groups -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

/-- The denominator in the prescribed class grows like the reciprocal
of the tolerance, with the lower bound given by the grid spacing. -/
def SpacingGrowth (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    (m R M r : ℕ) : Prop :=
  let D := multiMinimum (fun i j : I => i+j) m R M r
  (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    1/(Fintype.card I:ℝ) ≤ (D ε:ℝ)*ε ∧ (D ε:ℝ)*ε ≤ C) ∧
  Tendsto (fun ε : ℝ => Real.log (D ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 1)

/-- Round the desired denominator up on the progression 1 modulo mM.
A multiple at most M times as large then lies in the prescribed class. -/
theorem fixed_lift_growth {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    {m R M r : ℕ} (hm : 2 ≤ m) (hr : 0 < R) (hR : R < Fintype.card I)
    (hM : 0 < M) (h : FixedLift I m R) : SpacingGrowth I m R M r := by
  obtain ⟨F,hF⟩ := h
  let S := ∑ i, ∑ j, ∑ k, (F i j k:ℝ)^2
  let B := Real.sqrt S
  let D := multiMinimum (fun i j : I => i+j) m R M r
  let C := (M:ℝ) * (B + 1 + (m:ℝ)*M)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hC : 0 < C := by unfold C; positivity
  have hb (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1) :
      1/(Fintype.card I:ℝ) ≤ (D ε:ℝ)*ε ∧ (D ε:ℝ)*ε ≤ C := by
    refine ⟨multi_spacing hm he hR (multi_minimum_spec I hr hm hM r he).1,?_⟩
    let q := (m:ℝ)*M*ε
    have hq : 0 < q := by unfold q; positivity
    let t := ⌈B/q⌉₊
    have hl : B ≤ (t:ℝ)*q := (div_le_iff₀ hq).mp (Nat.le_ceil _)
    have ht : (t:ℝ)*q < B+q := by
      have hceil := Nat.ceil_lt_add_one (div_nonneg hB hq.le)
      exact (mul_lt_mul_of_pos_right hceil hq).trans_eq
        (by rw [add_mul,div_mul_cancel₀ _ hq.ne',one_mul])
    let d := 1 + m*M*t
    have hd : 0 < d := by unfold d; positivity
    have hmod : d ≡ 1 [MOD m] := by
      unfold d
      rw [Nat.mul_assoc]
      simpa only [Nat.add_zero] using Nat.ModEq.add_left 1 (dvd_mul_right m (M*t)).modEq_zero_nat
    have hc : Nat.Coprime d M := by
      unfold d
      rw [mul_comm m M,mul_assoc,Nat.coprime_add_mul_left_left]
      exact Nat.coprime_one_left _
    have hdε : (d:ℝ)*ε = ε + (t:ℝ)*q := by unfold d q; push_cast; ring
    have hf : MultiFeasible (fun i j : I => i+j) m R d ε := by
      apply residue_spacing_feasible hd F (hF d hd hmod)
      change S ≤ _
      rw [← mul_pow,hdε,← Real.sq_sqrt (show 0 ≤ S by unfold S; positivity)]
      exact pow_le_pow_left₀ hB (hl.trans (le_add_of_nonneg_left he.le)) 2
    obtain ⟨u,hf',hu',hle⟩ := multi_class_lift hM hf (hc.gcd_eq_one ▸ one_dvd r)
    have hmin : D ε ≤ u := Nat.sInf_le
      (s := {w | MultiFeasible (fun i j : I => i+j) m R w ε ∧ w ≡ r [MOD M]}) ⟨hf',hu'⟩
    calc
      _ ≤ ((d:ℝ)*M)*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hmin.trans hle) he.le
      _ = (M:ℝ) * (ε + (t:ℝ)*q) := by rw [← hdε]; ring
      _ ≤ C := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hq' : q ≤ (m:ℝ)*M := mul_le_of_le_one_right (by positivity) hu
        linarith only [hu,ht,hq']
  refine ⟨⟨C,hC,hb⟩,?_⟩
  have hl : 0 < 1/(Fintype.card I:ℝ) := by positivity
  simpa only [Nat.cast_one] using denominator_exponent (D := D) (k := 1) hl hC
    (fun ε he hu => by simpa only [pow_one] using hb ε he (by linarith))

end TongWorld.ArithmeticCuts
