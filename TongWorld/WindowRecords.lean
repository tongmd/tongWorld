import TongWorld.WindowLevel
import TongWorld.WindowAll
import TongWorld.AbelianRecords
import TongWorld.MultiTransport
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Rank budgets for exact merges on cyclic records -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {I : Type*} [Fintype I] [DecidableEq I] {n m R : ℕ}

/-- Transport a cyclic table through the decoder before taking any limits. -/
theorem window_record_minimum [NeZero n] (D : I → I → I) (e : I ≃ ZMod n)
    (h : ∀ i j, e (D i j) = e i + e j) (m R L r : ℕ) :
    multiMinimum D m R L r = multiMinimum (fun i j : ZMod n => i+j) m R L r := by
  funext ε
  unfold multiMinimum
  refine congrArg sInf (Set.ext fun d => and_congr_left' ?_)
  refine ⟨multi_reindex e (fun i j => (h i j).symm), multi_reindex e.symm ?_⟩
  intro i j
  apply e.injective
  rw [h,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- At prime cardinality every class minimum agrees with the cyclic
one, including at zero error. -/
theorem record_prime_minimum [NeZero n] {H : Type*} [Group H] [MulAction H I] (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
    (hI : Fintype.card I = n) (hn : n.Prime) (m R L r : ℕ) :
    multiMinimum D m R L r = multiMinimum (fun i j : ZMod n => i+j) m R L r := by
  letI := RecordMerge.recordGroup o D ht hD
  letI : Fact n.Prime := ⟨hn⟩
  let e : I ≃+ ZMod n := addEquivOfPrimeCardEq (p := n)
    (by rw [Nat.card_eq_fintype_card,hI]) (by rw [Nat.card_eq_fintype_card,ZMod.card])
  exact window_record_minimum D e.toEquiv (fun i j => map_add e i j) m R L r

/-- Prime cardinality forces the merge law to be cyclic, without any
assumption of faithfulness on the action. -/
theorem record_prime_rank {H : Type*} [Group H] [MulAction H I] (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
    (hI : Fintype.card I = n) (hn : n.Prime) (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) :
    let M := multiMinimum D m R 1 0
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (M ε:ℝ)^R * ε^(primeLevel n m R) ∧ (M ε:ℝ)^R * ε^(primeLevel n m R) ≤ B) ∧
    Tendsto (fun ε : ℝ => Real.log (M ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0)
      (𝓝 ((primeLevel n m R:ℝ)/R)) := by
  letI : NeZero n := ⟨hn.ne_zero⟩
  rw [record_prime_minimum o D ht hD hI hn]
  exact prime_rank_growth hn hm hr hR

/-- A cyclic labelling of the merge law suffices at arbitrary orders
and for every correction modulus. -/
theorem record_cycle_rank (D : I → I → I) (e : I ≃ ZMod n)
    (h : ∀ i j, e (D i j) = e i + e j) (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) :
    let M := multiMinimum D m R 1 0
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (M ε:ℝ)^R * ε^(cycleLevel n m R) ∧ (M ε:ℝ)^R * ε^(cycleLevel n m R) ≤ B) ∧
    Tendsto (fun ε : ℝ => Real.log (M ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0)
      (𝓝 ((cycleLevel n m R:ℝ)/R)) := by
  letI : NeZero n := ⟨(hr.trans hR).ne'⟩
  rw [window_record_minimum D e h]
  exact cycle_rank_growth hm hr hR

end TongWorld.ArithmeticCuts
