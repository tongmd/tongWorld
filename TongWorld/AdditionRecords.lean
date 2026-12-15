import TongWorld.RecordPrimes
import TongWorld.RecordRatio

/-! # Minimum denominators for addition on any finite abelian group -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable (I : Type*) [AddCommGroup I]

/-- Translation from zero reaches every element. -/
theorem addition_reach :
    Function.Surjective (fun g : Multiplicative I => g • (0 : I)) := by
  intro x
  exact ⟨Multiplicative.ofAdd x, show x + 0 = x from add_zero x⟩

/-- The two orders of applying translations give the same sum. -/
theorem addition_exact :
    RecordMerge.Exact (Multiplicative I) (0 : I) (fun i j : I => i+j) := by
  intro g h
  change (g.toAdd + 0) + (h.toAdd + 0) = (g.toAdd + h.toAdd) + 0 ∧
    (g.toAdd + 0) + (h.toAdd + 0) = (h.toAdd + g.toAdd) + 0
  simp [add_comm]

variable [Fintype I] [DecidableEq I] {m : ℕ}

/-- At fixed group and modulus the normalized minima lie between
positive constants, uniformly over all sufficiently small tolerances. -/
theorem addition_denominator_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) (r : Bool) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (mergeMinimum (fun i j : I => i+j) m ε r:ℝ)*ε^recordExponent (Fintype.card I) m r ∧
      (mergeMinimum (fun i j : I => i+j) m ε r:ℝ)*ε^recordExponent (Fintype.card I) m r ≤ b :=
  record_denominator_bounds 0 _ (addition_reach I) (addition_exact I) hn hm r

theorem addition_denominator_limit (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) (r : Bool) :
    Tendsto (fun ε : ℝ => Real.log (mergeMinimum (fun i j : I => i+j) m ε r:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (recordExponent (Fintype.card I) m r:ℝ)) :=
  record_denominator_limit 0 _ (addition_reach I) (addition_exact I) hn hm r

/-- A divisor of the modulus can be avoided at exponent |I|−1 exactly
when it is coprime to the order of the group. -/
theorem addition_avoidance_iff (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) {s : ℕ} (hsm : s ∣ m) :
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible (fun i j : I => i+j) m d ε ∧ Nat.Coprime d s ∧
        (d:ℝ)*ε^(Fintype.card I-1) ≤ C) ↔ Nat.Coprime (Fintype.card I) s :=
  record_avoidance_iff 0 _ (addition_reach I) (addition_exact I) hn hm hsm

/-- Every common prime eventually divides the unrestricted minimum. -/
theorem addition_minimum_primes (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Nat.Prime p → p ∣ Fintype.card I → p ∣ m →
      p ∣ mergeMinimum (fun i j : I => i+j) m ε false :=
  record_minimum_primes 0 _ (addition_reach I) (addition_exact I) hn hm

/-- A shared prime entails a relative penalty proportional to 1/ε. -/
theorem addition_ratio_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hnm : ¬ Nat.Coprime (Fintype.card I) m) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ ε * ((mergeMinimum (fun i j : I => i+j) m ε true:ℝ) /
        mergeMinimum (fun i j : I => i+j) m ε false) ∧
      ε * ((mergeMinimum (fun i j : I => i+j) m ε true:ℝ) /
        mergeMinimum (fun i j : I => i+j) m ε false) ≤ b :=
  record_ratio_bounds 0 _ (addition_reach I) (addition_exact I) hn hm hnm

/-- When the order and modulus are coprime the relative penalty stays bounded. -/
theorem addition_ratio_bounded (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hcop : Nat.Coprime (Fintype.card I) m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      1 ≤ (mergeMinimum (fun i j : I => i+j) m ε true:ℝ) /
        mergeMinimum (fun i j : I => i+j) m ε false ∧
      (mergeMinimum (fun i j : I => i+j) m ε true:ℝ) /
        mergeMinimum (fun i j : I => i+j) m ε false ≤ C :=
  record_ratio_bounded 0 _ (addition_reach I) (addition_exact I) hn hm hcop

end TongWorld.ArithmeticCuts
