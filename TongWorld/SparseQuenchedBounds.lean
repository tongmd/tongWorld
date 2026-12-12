import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace TongWorld

/-- Finite-ensemble Jensen / Annealed Upper Bound:
    for any finite probability distribution `p` on `Fin m` and strictly positive partition functions
    `Z : Fin m → ℝ`, the quenched free energy `∑ g, p g * log (Z g)` is bounded above by the
    annealed free energy `log (∑ g, p g * Z g)`. -/
theorem quenched_le_annealed_free_energy {m : ℕ} (p Z : Fin m → ℝ)
    (hp_nonneg : ∀ g, 0 ≤ p g)
    (hp_sum : ∑ g : Fin m, p g = 1)
    (hZ_pos : ∀ g, 0 < Z g) :
    ∑ g : Fin m, p g * Real.log (Z g) ≤ Real.log (∑ g : Fin m, p g * Z g) := by
  set M : ℝ := ∑ g : Fin m, p g * Z g
  have hM_pos : 0 < M := by
    have hne : ∃ g : Fin m, 0 < p g := by
      by_contra h
      push_neg at h
      have h0 : ∑ g : Fin m, p g = 0 :=
        Finset.sum_eq_zero fun g _ => le_antisymm (h g) (hp_nonneg g)
      linarith
    rcases hne with ⟨g0, hg0⟩
    have hterm : 0 < p g0 * Z g0 := mul_pos hg0 (hZ_pos g0)
    have hle : p g0 * Z g0 ≤ ∑ g : Fin m, p g * Z g :=
      Finset.single_le_sum (fun g _ => mul_nonneg (hp_nonneg g) (le_of_lt (hZ_pos g))) (Finset.mem_univ g0)
    linarith
  have hbound : ∀ g : Fin m, p g * (Real.log (Z g) - Real.log M) ≤ p g * (Z g / M - 1) := by
    intro g
    have hdiv_pos : 0 < Z g / M := div_pos (hZ_pos g) hM_pos
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (ne_of_gt (hZ_pos g)) (ne_of_gt hM_pos)] at hlog
    exact mul_le_mul_of_nonneg_left hlog (hp_nonneg g)
  have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hbound g
  have hlhs : ∑ g : Fin m, p g * (Real.log (Z g) - Real.log M) =
      (∑ g : Fin m, p g * Real.log (Z g)) - Real.log M := by
    calc
      ∑ g : Fin m, p g * (Real.log (Z g) - Real.log M)
          = ∑ g : Fin m, (p g * Real.log (Z g) - p g * Real.log M) := by
            refine Finset.sum_congr rfl fun g _ => by ring
      _ = (∑ g : Fin m, p g * Real.log (Z g)) - (∑ g : Fin m, p g * Real.log M) := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ g : Fin m, p g * Real.log (Z g)) - (∑ g : Fin m, p g) * Real.log M := by
            rw [Finset.sum_mul]
      _ = (∑ g : Fin m, p g * Real.log (Z g)) - Real.log M := by
            rw [hp_sum, one_mul]
  have hrhs : ∑ g : Fin m, p g * (Z g / M - 1) = 0 := by
    calc
      ∑ g : Fin m, p g * (Z g / M - 1)
          = ∑ g : Fin m, ((p g * Z g) / M - p g) := by
            refine Finset.sum_congr rfl fun g _ => by ring
      _ = (∑ g : Fin m, (p g * Z g) / M) - (∑ g : Fin m, p g) := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ g : Fin m, p g * Z g) / M - (∑ g : Fin m, p g) := by
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul]
      _ = M / M - 1 := by
            rw [hp_sum]
      _ = 0 := by
            rw [div_self (ne_of_gt hM_pos), sub_self]
  linarith

/-- Exact Tree / Bethe-Lattice Free Energy Per Site:
    for a tree with `V ≥ 1` vertices and `V - 1` edges whose single-edge angular integral is `c₀ > 0`,
    the exact partition function `Z_T = c₀^(V - 1)` has free energy per site `((V - 1)/V) * log c₀`. -/
theorem tree_free_energy_per_site (V : ℕ) (c₀ : ℝ) :
    (1 / (V : ℝ)) * Real.log (c₀ ^ (V - 1)) = (((V - 1 : ℕ) : ℝ) / (V : ℝ)) * Real.log c₀ := by
  rw [Real.log_pow]
  ring

/-- Exact finite-size correction of tree free energy per site relative to the infinite Bethe limit `log c₀`:
    for `V ≥ 1`, `(1/V) * log (c₀^(V-1)) - log c₀ = -(1/V) * log c₀`. -/
theorem tree_free_energy_finite_size_gap {V : ℕ} (hV : 1 ≤ V) (c₀ : ℝ) :
    (1 / (V : ℝ)) * Real.log (c₀ ^ (V - 1)) - Real.log c₀ = -(1 / (V : ℝ)) * Real.log c₀ := by
  rw [tree_free_energy_per_site]
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hV)
  have hsub : ((V - 1 : ℕ) : ℝ) = (V : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hV
  rw [hsub]
  field_simp [ne_of_gt hV_pos]
  ring

/-- Bethe-lattice critical inverse temperature `β_c^{Bethe}(c) = (1/2) log(c / (c - 2))`
    for the `c`-regular Ising model (`(c - 1) tanh(β_c) = 1`), defined for `c ≥ 3`. -/
noncomputable def betheIsingCriticalBeta (c : ℕ) : ℝ :=
  (1 / 2) * Real.log ((c : ℝ) / ((c : ℝ) - 2))

/-- Exact Bethe self-consistency check: `exp(2 β_c^{Bethe}(c)) = c / (c - 2)` for `c ≥ 3`. -/
theorem exp_two_betheIsingCriticalBeta {c : ℕ} (hc : 3 ≤ c) :
    Real.exp (2 * betheIsingCriticalBeta c) = (c : ℝ) / ((c : ℝ) - 2) := by
  unfold betheIsingCriticalBeta
  have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hpos : 0 < (c : ℝ) / ((c : ℝ) - 2) := by
    apply div_pos <;> linarith
  have h2 : 2 * ((1 / 2) * Real.log ((c : ℝ) / ((c : ℝ) - 2))) = Real.log ((c : ℝ) / ((c : ℝ) - 2)) := by
    ring
  rw [h2, Real.exp_log hpos]

/-- Exact finite-connectivity critical threshold shift:
    for every `c ≥ 3`, the Bethe-lattice critical inverse temperature `β_c^{Bethe}(c)`
    is strictly larger than the dense mean-field threshold `1 / c`. -/
theorem bethe_threshold_gt_dense_mf {c : ℕ} (hc : 3 ≤ c) :
    (1 : ℝ) / (c : ℝ) < betheIsingCriticalBeta c := by
  unfold betheIsingCriticalBeta
  have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hcm2_pos : (0 : ℝ) < (c : ℝ) - 2 := by linarith
  have hne : -(2 : ℝ) / (c : ℝ) ≠ 0 := by
    apply div_ne_zero (by norm_num) (ne_of_gt hc_pos)
  have hexp_neg : -(2 : ℝ) / (c : ℝ) + 1 < Real.exp (-(2 : ℝ) / (c : ℝ)) :=
    Real.add_one_lt_exp hne
  have hlhs_eq : -(2 : ℝ) / (c : ℝ) + 1 = ((c : ℝ) - 2) / (c : ℝ) := by
    field_simp [ne_of_gt hc_pos]
    ring
  rw [hlhs_eq] at hexp_neg
  have hlhs_pos : 0 < ((c : ℝ) - 2) / (c : ℝ) := div_pos hcm2_pos hc_pos
  have hinv : (Real.exp (-(2 : ℝ) / (c : ℝ)))⁻¹ < (((c : ℝ) - 2) / (c : ℝ))⁻¹ :=
    inv_strictAnti₀ hlhs_pos hexp_neg
  rw [← Real.exp_neg, neg_div, neg_neg, inv_div] at hinv
  have hlog : Real.log (Real.exp (2 / (c : ℝ))) < Real.log ((c : ℝ) / ((c : ℝ) - 2)) :=
    Real.log_lt_log (Real.exp_pos _) hinv
  rw [Real.log_exp] at hlog
  have hhalf : (1 : ℝ) / (c : ℝ) = (1 / 2) * (2 / (c : ℝ)) := by ring
  linarith

end TongWorld
