import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # First variation of the continuous Fisher functional

The action is an interval integral of actual derivatives. Its first variation
is obtained by expanding the perturbed action and applying integration by parts
with explicit vanishing endpoint variations. -/
namespace TongWorld
open MeasureTheory

noncomputable def amplitudeFisher (a b : ℝ) (R : ℝ → ℝ) : ℝ :=
  4 * ∫ x in a..b, deriv R x ^ 2

noncomputable def densityFisher (a b : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, deriv ρ x ^ 2 / ρ x

theorem fisher_amplitude_identity (a b : ℝ) (R : ℝ → ℝ)
    (hR : Differentiable ℝ R) (hn : ∀ x, R x ≠ 0) :
    densityFisher a b (fun x => R x ^ 2) = amplitudeFisher a b R := by
  have hd (x : ℝ) : deriv (fun y => R y ^ 2) x = 2 * R x * deriv R x := by
    convert ((hR x).hasDerivAt.pow 2).deriv using 1
    ring
  unfold densityFisher amplitudeFisher
  simp_rw [hd]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  field_simp [hn x]
  ring

theorem amplitudeFisher_perturbation (a b : ℝ) (R η : ℝ → ℝ)
    (hR : Differentiable ℝ R) (hη : Differentiable ℝ η)
    (hcR : Continuous (deriv R)) (hcη : Continuous (deriv η)) (ε : ℝ) :
    amplitudeFisher a b (fun x => R x + ε * η x) =
      4 * ((∫ x in a..b, deriv R x ^ 2) +
        2 * ε * (∫ x in a..b, deriv R x * deriv η x) +
          ε ^ 2 * (∫ x in a..b, deriv η x ^ 2)) := by
  have hd (x : ℝ) : deriv (fun y => R y + ε * η y) x = deriv R x + ε * deriv η x :=
    ((hR x).hasDerivAt.add ((hη x).hasDerivAt.const_mul ε)).deriv
  have hi0 : IntervalIntegrable (fun x => deriv R x ^ 2) volume a b :=
    (hcR.pow 2).intervalIntegrable a b
  have hi1 : IntervalIntegrable (fun x => deriv R x * deriv η x) volume a b :=
    (hcR.mul hcη).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun x => deriv η x ^ 2) volume a b :=
    (hcη.pow 2).intervalIntegrable a b
  unfold amplitudeFisher
  simp_rw [hd]
  congr 1
  calc
    (∫ x in a..b, (deriv R x + ε * deriv η x) ^ 2) =
        ∫ x in a..b, (deriv R x ^ 2 + (2 * ε) * (deriv R x * deriv η x)) +
          ε ^ 2 * deriv η x ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hi0.add (hi1.const_mul _)) (hi2.const_mul _),
        intervalIntegral.integral_add hi0 (hi1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem amplitudeFisher_hasDerivAt (a b : ℝ) (R η : ℝ → ℝ)
    (hR : Differentiable ℝ R) (hη : Differentiable ℝ η)
    (hcR : Continuous (deriv R)) (hcη : Continuous (deriv η)) :
    HasDerivAt (fun ε => amplitudeFisher a b (fun x => R x + ε * η x))
      (8 * ∫ x in a..b, deriv R x * deriv η x) 0 := by
  have hf : (fun ε => amplitudeFisher a b (fun x => R x + ε * η x)) =
      fun ε => 4 * ((∫ x in a..b, deriv R x ^ 2) +
        (2 * ε) * (∫ x in a..b, deriv R x * deriv η x) +
          ε ^ 2 * (∫ x in a..b, deriv η x ^ 2)) := by
    funext ε
    exact amplitudeFisher_perturbation a b R η hR hη hcR hcη ε
  rw [hf]
  have hd := (((hasDerivAt_const (0 : ℝ) (∫ x in a..b, deriv R x ^ 2)).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const
        (∫ x in a..b, deriv R x * deriv η x))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (∫ x in a..b, deriv η x ^ 2))).const_mul 4
  convert hd using 1
  simp only [id_eq]
  ring

/-- The Euler variation of the Fisher action in amplitude coordinates is
`-8 R''`. The boundary term is removed by the admissible endpoint conditions. -/
theorem amplitudeFisher_first_variation (a b : ℝ) (R η : ℝ → ℝ)
    (hR : Differentiable ℝ R) (hη : Differentiable ℝ η)
    (hR₂ : Differentiable ℝ (deriv R))
    (hcR₂ : Continuous (deriv (deriv R))) (hcη : Continuous (deriv η))
    (ha : η a = 0) (hb : η b = 0) :
    HasDerivAt (fun ε => amplitudeFisher a b (fun x => R x + ε * η x))
      (-8 * ∫ x in a..b, deriv (deriv R) x * η x) 0 := by
  have hd := amplitudeFisher_hasDerivAt a b R η hR hη hR₂.continuous hcη
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hR₂ x).hasDerivAt) (fun x _ => (hη x).hasDerivAt)
    (hcR₂.intervalIntegrable a b) (hcη.intervalIntegrable a b)
  simp only [ha, hb, mul_zero, sub_zero, zero_sub] at hi
  rw [hi] at hd
  convert hd using 1
  ring

end TongWorld
