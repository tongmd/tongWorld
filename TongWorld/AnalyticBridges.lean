import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace TongWorld

/-- Finite-space Cramér–Chernoff exponential concentration bridge:
    for any finite probability weights `p : Fin N → ℝ` (`p ω ≥ 0`), observable `X : Fin N → ℝ`,
    threshold `a : ℝ`, and tilting parameter `t ≥ 0`, the tail probability satisfies
    `∑_{ω : X ω ≥ a} p ω ≤ exp(-t * a) * ∑_ω p ω * exp(t * X ω)`. -/
theorem finite_cramer_chernoff_upper {N : ℕ} (p X : Fin N → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ X ω), p ω ≤
      Real.exp (-(t * a)) * ∑ ω : Fin N, p ω * Real.exp (t * X ω) := by
  have hexp_pos : 0 < Real.exp (t * a) := Real.exp_pos (t * a)
  have h1 :
      Real.exp (t * a) * ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ X ω), p ω ≤
      ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ X ω), p ω * Real.exp (t * X ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    have haX : a ≤ X ω := (Finset.mem_filter.mp hω).2
    have hta : t * a ≤ t * X ω := mul_le_mul_of_nonneg_left haX ht
    have hexp_le : Real.exp (t * a) ≤ Real.exp (t * X ω) := Real.exp_le_exp.mpr hta
    nlinarith [hp ω]
  have h2 :
      ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ X ω), p ω * Real.exp (t * X ω) ≤
      ∑ ω : Fin N, p ω * Real.exp (t * X ω) := by
    refine Finset.sum_le_univ_sum_of_nonneg fun ω => ?_
    exact mul_nonneg (hp ω) (le_of_lt (Real.exp_pos _))
  have h12 := le_trans h1 h2
  have hmul :
      Real.exp (-(t * a)) * (Real.exp (t * a) * ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ X ω), p ω) ≤
      Real.exp (-(t * a)) * ∑ ω : Fin N, p ω * Real.exp (t * X ω) :=
    mul_le_mul_of_nonneg_left h12 (le_of_lt (Real.exp_pos _))
  have hcancel :
      Real.exp (-(t * a)) * (Real.exp (t * a) * ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ X ω), p ω) =
      ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ X ω), p ω := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith

/-- Product-space MGF factorization identity on `Fin N × Fin M`:
    for independent factor weights `p, q` and additive observable `X i + Y j`,
    `∑ (i, j), (p i * q j) * exp(t * (X i + Y j)) = (∑ i, p i * exp(t * X i)) * (∑ j, q j * exp(t * Y j))`. -/
theorem product_mgf_factorization {N M : ℕ} (p X : Fin N → ℝ) (q Y : Fin M → ℝ) (t : ℝ) :
    ∑ i : Fin N, ∑ j : Fin M, (p i * q j) * Real.exp (t * (X i + Y j)) =
      (∑ i : Fin N, p i * Real.exp (t * X i)) * (∑ j : Fin M, q j * Real.exp (t * Y j)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, Real.exp_add]
  ring

/-- Large-SCC Super-Exponential Suppression Bridge:
    for any penalty rate `α > 0`, linear growth rate `β ≥ 0`, and size `n : ℕ` satisfying
    `α * n ≥ β + 1`, the ratio of a super-exponentially penalized non-modular configuration
    `exp(-α n² + β n)` to unity is strictly bounded by `exp(-n)`. -/
theorem large_scc_superexponential_suppression {α β : ℝ} {n : ℕ}
    (hdom : β + 1 ≤ α * (n : ℝ)) :
    Real.exp (-(α * ((n : ℝ) ^ 2)) + β * (n : ℝ)) ≤ Real.exp (-(n : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- Concrete exponential decay rate bound: `exp(-n) ≤ 1 / (1 + n)` for all `n : ℕ`. -/
theorem exp_neg_nat_le_inv_succ (n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ 1 / (1 + (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  rw [le_div_iff₀ hn_pos, Real.exp_neg]
  have h := Real.add_one_le_exp (n : ℝ)
  have h1 : (Real.exp (n : ℝ))⁻¹ * (1 + (n : ℝ)) ≤ (Real.exp (n : ℝ))⁻¹ * Real.exp (n : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (inv_pos.mpr (Real.exp_pos _)))
  rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _))] at h1
  exact h1

end TongWorld
