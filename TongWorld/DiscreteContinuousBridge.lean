import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace TongWorld

/-- Discrete `q`-state cyclic angle `θ_q(k) = 2πk / q`. -/
noncomputable def cyclicAngle (q : ℕ) (k : Fin q) : ℝ :=
  2 * Real.pi * (k : ℝ) / (q : ℝ)

/-- Centered `m`-th cosine moment on the uniform `ℤ_q` alphabet. -/
noncomputable def cyclicCosMoment (q m : ℕ) : ℝ :=
  (1 / (q : ℝ)) * ∑ k : Fin q, (Real.cos (cyclicAngle q k)) ^ m

/-- Exact quartic stiffness formula `c_4(μ_2, μ_4) = (3 μ_2^2 - μ_4)/(24 μ_2^4) + 1/(4 μ_2)`. -/
noncomputable def quarticStiffnessFormula (μ₂ μ₄ : ℝ) : ℝ :=
  (3 * μ₂ ^ 2 - μ₄) / (24 * μ₂ ^ 4) + 1 / (4 * μ₂)

/-- Fundamental discrete character orthogonality on `ℤ_q`:
for `1 ≤ m < q`, `∑_{k=0}^{q-1} cos(2π m k / q) = 0`. -/
theorem sum_cos_mul_cyclicAngle_eq_zero {q m : ℕ} (hm0 : 1 ≤ m) (hmq : m < q) :
    (∑ k : Fin q, Real.cos ((m : ℝ) * cyclicAngle q k)) = 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  let θ : ℝ := 2 * Real.pi * (m : ℝ) / (q : ℝ)
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hθ_pos : 0 < θ := by
    unfold θ
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  have hθ_lt : θ < 2 * Real.pi := by
    unfold θ
    rw [div_lt_iff₀ hqpos]
    have hmqR : (m : ℝ) < (q : ℝ) := by exact_mod_cast hmq
    have h2pi : 0 < 2 * Real.pi := by positivity
    nlinarith
  have hζ_ne_one : ζ ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hcos_lt : Real.cos θ < 1 := by
      by_cases hpi : θ ≤ Real.pi
      · have h0 : Real.cos 0 = 1 := Real.cos_zero
        have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
          ⟨hθ_pos.le, hpi⟩ hθ_pos
        linarith
      · push_neg at hpi
        have h2pi_sub : 0 < 2 * Real.pi - θ := by linarith
        have h2pi_le : 2 * Real.pi - θ ≤ Real.pi := by linarith
        have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
          ⟨h2pi_sub.le, h2pi_le⟩ h2pi_sub
        rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt
        exact hlt
    linarith
  have hζ_pow : ζ ^ q = 1 := by
    rw [← Complex.exp_nat_mul]
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
    have harg : (q : ℂ) * ((θ : ℂ) * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold θ
      push_cast
      field_simp [hqC]
      ring
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  have hgeom : (∑ k ∈ Finset.range q, ζ ^ k) = 0 := by
    have h := geom_sum_mul ζ q
    rw [hζ_pow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ_ne_one)
  have hfin : (∑ k : Fin q, ζ ^ (k : ℕ)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) q]
    exact hgeom
  have hre := congrArg Complex.re hfin
  rw [Complex.re_sum, Complex.zero_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul]
  have harg : (k : ℂ) * ((θ : ℂ) * Complex.I) =
      (((m : ℝ) * cyclicAngle q k : ℝ) : ℂ) * Complex.I := by
    unfold θ cyclicAngle
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- First moment vanishes for all `q ≥ 2`: `μ_1(q) = 0`. -/
theorem cyclicCosMoment_one {q : ℕ} (hq : 2 ≤ q) : cyclicCosMoment q 1 = 0 := by
  unfold cyclicCosMoment
  have h := sum_cos_mul_cyclicAngle_eq_zero (q := q) (m := 1) (by omega) (by omega)
  simp only [pow_one, Nat.cast_one, one_mul] at h ⊢
  rw [h, mul_zero]

/-- Binary Ising second moment `μ_2(2) = 1`. -/
theorem cyclicCosMoment_two_of_q2 : cyclicCosMoment 2 2 = 1 := by
  unfold cyclicCosMoment cyclicAngle
  rw [Fin.sum_univ_two]
  simp [Real.cos_pi]
  norm_num

/-- Second moment matches continuous `S^1` Haar (`μ_2(q) = 1/2`) for all `q ≥ 3`. -/
theorem cyclicCosMoment_two {q : ℕ} (hq : 3 ≤ q) : cyclicCosMoment q 2 = 1 / 2 := by
  unfold cyclicCosMoment
  have h2 := sum_cos_mul_cyclicAngle_eq_zero (q := q) (m := 2) (by omega) (by omega)
  have hsum : (∑ k : Fin q, (Real.cos (cyclicAngle q k)) ^ 2) = (q : ℝ) / 2 := by
    have hident : ∀ k : Fin q, (Real.cos (cyclicAngle q k)) ^ 2 =
        1 / 2 + (1 / 2) * Real.cos ((2 : ℝ) * cyclicAngle q k) := by
      intro k
      have h := Real.cos_two_mul (cyclicAngle q k)
      linarith
    simp_rw [hident, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Nat.cast_ofNat] at h2
    rw [h2, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [hsum]
  field_simp [hq0]

/-- Third moment is strictly positive at `q = 3` (`μ_3(3) = 1/4`), driving the first-order transition. -/
theorem cyclicCosMoment_three_of_q3 : cyclicCosMoment 3 3 = 1 / 4 := by
  unfold cyclicCosMoment cyclicAngle
  rw [Fin.sum_univ_three]
  have hc1 : Real.cos (2 * Real.pi * 1 / 3) = -1 / 2 := by
    have h : 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hc2 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    have h : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h, Real.cos_add_pi, Real.cos_pi_div_three]
    ring
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    mul_zero, zero_div, Real.cos_zero]
  rw [hc1, hc2]
  norm_num

/-- Third moment vanishes (`μ_3(q) = 0`) for all `q ≥ 4`. -/
theorem cyclicCosMoment_three {q : ℕ} (hq : 4 ≤ q) : cyclicCosMoment q 3 = 0 := by
  unfold cyclicCosMoment
  have h1 := sum_cos_mul_cyclicAngle_eq_zero (q := q) (m := 1) (by omega) (by omega)
  have h3 := sum_cos_mul_cyclicAngle_eq_zero (q := q) (m := 3) (by omega) (by omega)
  have hident : ∀ k : Fin q, (Real.cos (cyclicAngle q k)) ^ 3 =
      (3 / 4) * Real.cos ((1 : ℝ) * cyclicAngle q k) +
      (1 / 4) * Real.cos ((3 : ℝ) * cyclicAngle q k) := by
    intro k
    have h := Real.cos_three_mul (cyclicAngle q k)
    simp only [one_mul]
    linarith
  simp_rw [hident, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h3
  rw [h1, h3]
  ring

/-- Fourth moment at `q = 2` (`μ_4(2) = 1`). -/
theorem cyclicCosMoment_four_of_q2 : cyclicCosMoment 2 4 = 1 := by
  unfold cyclicCosMoment cyclicAngle
  rw [Fin.sum_univ_two]
  simp [Real.cos_pi]
  norm_num

/-- Fourth moment at `q = 4` (`μ_4(4) = 1/2`). -/
theorem cyclicCosMoment_four_of_q4 : cyclicCosMoment 4 4 = 1 / 2 := by
  unfold cyclicCosMoment cyclicAngle
  rw [Fin.sum_univ_four]
  have h1 : 2 * Real.pi * 1 / 4 = Real.pi / 2 := by ring
  have h2 : 2 * Real.pi * 2 / 4 = Real.pi := by ring
  have h3 : 2 * Real.pi * 3 / 4 = Real.pi / 2 + Real.pi := by ring
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    mul_zero, zero_div, Real.cos_zero]
  change (1 / (4 : ℝ)) * (1 ^ 4 + Real.cos (2 * Real.pi * 1 / 4) ^ 4 +
    Real.cos (2 * Real.pi * 2 / 4) ^ 4 + Real.cos (2 * Real.pi * 3 / 4) ^ 4) = 1 / 2
  rw [h1, h2, h3, Real.cos_pi_div_two, Real.cos_pi, Real.cos_add_pi, Real.cos_pi_div_two]
  norm_num

/-- Fourth moment matches continuous `S^1` Haar (`μ_4(q) = 3/8`) identically for all `q ≥ 5`. -/
theorem cyclicCosMoment_four {q : ℕ} (hq : 5 ≤ q) : cyclicCosMoment q 4 = 3 / 8 := by
  unfold cyclicCosMoment
  have h2 := sum_cos_mul_cyclicAngle_eq_zero (q := q) (m := 2) (by omega) (by omega)
  have h4 := sum_cos_mul_cyclicAngle_eq_zero (q := q) (m := 4) (by omega) (by omega)
  have hident : ∀ k : Fin q, (Real.cos (cyclicAngle q k)) ^ 4 =
      3 / 8 + (1 / 2) * Real.cos ((2 : ℝ) * cyclicAngle q k) +
      (1 / 8) * Real.cos ((4 : ℝ) * cyclicAngle q k) := by
    intro k
    have hc2 := Real.cos_two_mul (cyclicAngle q k)
    have hc4 := Real.cos_two_mul (2 * cyclicAngle q k)
    have h4eq : 2 * (2 * cyclicAngle q k) = 4 * cyclicAngle q k := by ring
    rw [h4eq] at hc4
    nlinarith
  have hsum : (∑ k : Fin q, (Real.cos (cyclicAngle q k)) ^ 4) = (3 / 8) * (q : ℝ) := by
    simp_rw [hident, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Nat.cast_ofNat] at h2 h4
    rw [h2, h4, mul_zero, mul_zero, add_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [hsum]
  field_simp [hq0]

/-- Exact critical threshold and quartic stiffness classification across finite alphabets:
- `q = 2` (Ising / Paper I binary): `γ_c = 1/2`, `c_4 = 1/3`
- `q = 4` (anisotropic clock): `γ_c = 1`, `c_4 = 2/3`
- `q ≥ 5` (exact `S^1` invariance / Paper II): `γ_c = 1`, `c_4 = 3/4`. -/
theorem discrete_quartic_stiffness_q2 :
    1 / (2 * cyclicCosMoment 2 2) = 1 / 2 ∧
    quarticStiffnessFormula (cyclicCosMoment 2 2) (cyclicCosMoment 2 4) = 1 / 3 := by
  rw [cyclicCosMoment_two_of_q2, cyclicCosMoment_four_of_q2, quarticStiffnessFormula]
  norm_num

theorem discrete_quartic_stiffness_q4 :
    1 / (2 * cyclicCosMoment 4 2) = 1 ∧
    quarticStiffnessFormula (cyclicCosMoment 4 2) (cyclicCosMoment 4 4) = 2 / 3 := by
  rw [cyclicCosMoment_two (by omega), cyclicCosMoment_four_of_q4, quarticStiffnessFormula]
  norm_num

theorem discrete_quartic_stiffness_ge_five {q : ℕ} (hq : 5 ≤ q) :
    1 / (2 * cyclicCosMoment q 2) = 1 ∧
    quarticStiffnessFormula (cyclicCosMoment q 2) (cyclicCosMoment q 4) = 3 / 4 := by
  rw [cyclicCosMoment_two (by omega), cyclicCosMoment_four hq, quarticStiffnessFormula]
  norm_num

end TongWorld
