import TongWorld.CutSharpLower
import TongWorld.CutSharpUpper
import TongWorld.CutScale

/-! # The minimum denominator itself at high precision

For N=s+R and q=min R s, put x=(√(s/N)/ε)^(1/q). Once x≥1,
both denominator minima lie in [x^s,(x+C)^s] for an explicit C.
Hence at fixed dimensions and modulus the leading constant is exact,
including when R does not divide N.
-/

namespace TongWorld.ArithmeticCuts
open Matrix Filter Topology
open scoped Classical
noncomputable section

variable {s m R : ℕ} {ε : ℝ}

theorem sharp_cut_sandwich (hs : 0 < s) (hr : 0 < R) (hm : 2 ≤ m)
    (he : 0 < ε) (hx : 1 ≤ cutScale s R ε) (restrict : Bool) :
    let x := cutScale s R ε
    let D := identityMinimum (s+R) m R ε restrict
    (CutFeasible (1 : Matrix (Fin (s+R)) (Fin (s+R)) ℝ) m R D ε ∧
      (restrict = true → Nat.Coprime D m)) ∧
    x^s ≤ (D:ℝ) ∧ (D:ℝ) ≤ (x + factorSpacing s m)^s := by
  have h := cutScale_spec hs hr he
  obtain ⟨hf,hu⟩ := cut_sharp_upper hr hs hm hx h restrict
  exact ⟨hf,cut_sharp_lower hs hr hm hx h hf.1,hu⟩

theorem sharp_cut_relative (hs : 0 < s) (hr : 0 < R) (hm : 2 ≤ m)
    (he : 0 < ε) (hx : 1 ≤ cutScale s R ε) (restrict : Bool) :
    let x := cutScale s R ε
    let D := identityMinimum (s+R) m R ε restrict
    1 ≤ (D:ℝ) / x^s ∧ (D:ℝ) / x^s ≤ Real.exp (s * (factorSpacing s m:ℝ) / x) := by
  obtain ⟨_,hl,hu⟩ := sharp_cut_sandwich hs hr hm he hx restrict
  let x := cutScale s R ε
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hf := Real.add_one_le_exp ((factorSpacing s m:ℝ)/x)
  refine ⟨(one_le_div (pow_pos hp s)).mpr hl,
    (div_le_div_of_nonneg_right hu (pow_nonneg hp.le _)).trans ?_⟩
  change (x + (factorSpacing s m:ℝ))^s / x^s ≤ Real.exp (_ / x)
  rw [← div_pow,add_div,div_self hp.ne',add_comm,mul_div_assoc,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) hf s

/-- The same relative estimate works when all three integer parameters vary. -/
theorem varying_sharp_cut_limit (s R m : ℕ → ℕ) (ε : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 0 < s n) (hr : ∀ᶠ n in atTop, 0 < R n)
    (hm : ∀ᶠ n in atTop, 2 ≤ m n) (hp : ∀ᶠ n in atTop, 0 < ε n)
    (hx : ∀ᶠ n in atTop, 1 ≤ cutScale (s n) (R n) (ε n))
    (hc : Tendsto (fun n => (s n:ℝ) * factorSpacing (s n) (m n) /
      cutScale (s n) (R n) (ε n)) atTop (𝓝 0)) (restrict : Bool) :
    Tendsto (fun n => (identityMinimum (s n + R n) (m n) (R n) (ε n) restrict:ℝ) /
      (Real.sqrt ((s n:ℝ)/(s n+R n:ℝ)) / ε n) ^ (max 1 ((s n:ℝ)/R n))) atTop (𝓝 1) := by
  have hu := hc.rexp
  rw [Real.exp_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hs,hr,hm,hp,hx] with n a b c d e
    rw [← cutScale_pow a b d]
    exact (sharp_cut_relative a b c d e restrict).1
  · filter_upwards [hs,hr,hm,hp,hx] with n a b c d e
    rw [← cutScale_pow a b d]
    exact (sharp_cut_relative a b c d e restrict).2

/-- Arbitrary fixed rank strictly between zero and the dimension. -/
theorem fixed_rank_denominator_limit (hs : 0 < s) (hr : 0 < R) (hm : 2 ≤ m)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < ε n)
    (restrict : Bool) :
    Tendsto (fun n => (identityMinimum (s+R) m R (ε n) restrict:ℝ) /
      (Real.sqrt ((s:ℝ)/(s+R:ℝ)) / ε n) ^ (max 1 ((s:ℝ)/R))) atTop (𝓝 1) := by
  have hx := cutScale_tendsto hs hr ε he hp
  exact varying_sharp_cut_limit (fun _ => s) (fun _ => R) (fun _ => m) ε
    (Eventually.of_forall fun _ => hs) (Eventually.of_forall fun _ => hr)
    (Eventually.of_forall fun _ => hm) hp (hx.eventually (eventually_ge_atTop 1))
    (hx.const_div_atTop _) restrict

theorem shared_index_denominator_limit {W J : Type*} [Fintype W] [Fintype J]
    (S : J → Finset W) (q : J → ℕ) (C : Finset W) (hq : ∀ j, 0 < q j)
    (hdim : crossingDimension S q C = s + R) (hs : 0 < s) (hr : 0 < R) (hm : 2 ≤ m)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < ε n)
    (restrict : Bool) :
    Tendsto (fun n => (cutMinimum (sharedIndexCut S q C) m R (ε n) restrict:ℝ) /
      (Real.sqrt ((s:ℝ)/(s+R:ℝ)) / ε n) ^ (max 1 ((s:ℝ)/R))) atTop (𝓝 1) := by
  refine (fixed_rank_denominator_limit hs hr hm ε he hp restrict).congr (fun n => ?_)
  rw [shared_index_minimum S q C hq,hdim]

end
end TongWorld.ArithmeticCuts
