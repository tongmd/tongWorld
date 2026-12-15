import TongWorld.ResidueCapacity
import TongWorld.UniversalPacking

/-!
# Quadratic denominator cost for unrestricted residue tables

The cost is logarithmic in the common output denominator. Uniform recovery
of arbitrary tables at half-unit accuracy requires order N² log m bits.
This holds even when a different denominator is allowed for each table.
The upper bound uses one denominator coprime to m for the entire family.
-/

namespace TongWorld.ArithmeticCuts
open scoped Classical
noncomputable section

variable {N m D : ℕ}

/-- A common denominator at most m^(4 N²) suffices for every table. -/
theorem universal_coprime_budget (hN : 0 < N) (hm : 2 ≤ m) :
    ∃ d : ℕ, d ≤ m^(4*N^2) ∧ Nat.Coprime d m ∧ ∀ T : ResidueTable N m, FitsGrid T d := by
  have h5 : 5 ≤ m^3 := (show 5 ≤ (2:ℕ)^3 by decide).trans (Nat.pow_le_pow_left hm 3)
  have hbase : 5*m ≤ m^4 := (Nat.mul_le_mul_right m h5).trans_eq (pow_succ m 3).symm
  refine ⟨universalDenominator N m, ?_, ?_, fun T => ?_⟩
  · rw [universalDenominator, pow_mul]
    exact (Nat.sub_le _ 1).trans (Nat.pow_le_pow_left hbase _)
  · have hpow : 1 < 5*m := by omega
    exact cyclic_denominator_coprime (pow_pos hN 2) hpow (dvd_mul_left _ _)
  · obtain ⟨hd,_,he⟩ := universal_packing hN hm T
    exact ⟨hd,he⟩

/-- A necessary inequality for a budget that covers every residue tensor. -/
theorem universal_budget_necessary (hm : 2 ≤ m)
    (h : ∀ T : ResidueTable N m, FitsBudget T D) :
    m^(N^3) ≤ D * (D*m)^(3*N) := by
  rw [← residue_table_card]
  exact (Fintype.card_le_of_injective (fun T : ResidueTable N m =>
    (⟨T,h T⟩ : {T : ResidueTable N m // FitsBudget T D}))
      (fun _ _ he => congrArg Subtype.val he)).trans (residue_capacity N D (by omega))

theorem universal_log_lower (hm : 2 ≤ m)
    (h : ∀ T : ResidueTable N m, FitsBudget T D) :
    ((N:ℝ)^3 - 3*N) * Real.log m ≤ (3*(N:ℝ) + 1) * Real.log D := by
  have hc := universal_budget_necessary hm h
  have hm0 : 0 < m := by omega
  have hd : 0 < D := by
    by_contra! hh
    rw [show D = 0 by omega, zero_mul] at hc
    exact (Nat.not_lt_of_ge hc) (by positivity)
  have he := Real.log_le_log (by positivity : (0:ℝ) < (m:ℝ)^(N^3))
    (show (m:ℝ)^(N^3) ≤ (D:ℝ)*((D:ℝ)*m)^(3*N) by exact_mod_cast hc)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity)] at he
  push_cast at he
  linarith

private theorem exponent_bound (hN : 4 ≤ N) :
    N^2/6 + (N^2/6+1)*(3*N) + N^3/4 ≤ N^3 := by
  have h1 : 6 * (N^2/6) ≤ N^2 := Nat.mul_div_le _ _
  have h2 : 4 * (N^3/4) ≤ N^3 := Nat.mul_div_le _ _
  have h3 : 2*N + 36 ≤ 3*N^2 := by nlinarith
  linarith only [h1,h2,Nat.mul_le_mul_right N h3,Nat.mul_le_mul_right N h1]

/-- Under the uniform law, the fraction of tables with any denominator
at most m^floor(N²/6) is at most m^(-floor(N³/4)). The statement is
cross-multiplied so that even the exceptional count is exact in ℕ. -/
theorem rare_small_denominators (hN : 4 ≤ N) (hm : 2 ≤ m) :
    Fintype.card {T : ResidueTable N m // FitsBudget T (m^(N^2/6))} * m^(N^3/4) ≤
      Fintype.card (ResidueTable N m) := by
  rw [residue_table_card]
  apply (Nat.mul_le_mul_right _ (residue_capacity N (m^(N^2/6)) (show 0 < m by omega))).trans
  rw [← pow_succ, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (exponent_bound hN)

/-- There is a table that defeats every smaller budget, with no
coprimality restriction on the approximant. -/
theorem hard_residue_table (hN : 4 ≤ N) (hm : 2 ≤ m) :
    ∃ T : ResidueTable N m, ∀ d, FitsGrid T d → m^(N^2/6) < d := by
  by_contra! h
  have hc := universal_budget_necessary hm (D := m^(N^2/6)) (N := N) (fun T => by
    obtain ⟨d, hd, he⟩ := h T
    exact ⟨d,he,hd⟩)
  rw [← pow_succ, ← pow_mul, ← pow_add] at hc
  have hex := exponent_bound hN
  have hpos : 4 ≤ N^3 := (show 4 ≤ (4:ℕ)^3 by decide).trans (Nat.pow_le_pow_left hN _)
  exact (Nat.not_lt_of_ge hc) (Nat.pow_lt_pow_of_lt hm (by omega))

end
end TongWorld.ArithmeticCuts
