import TongWorld.FiveExponent
import TongWorld.MultiRecords

/-! # Denominator growth for exact record merges on five labels -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

/-- An additive change of labels preserves every feasible set before taking the infimum. -/
theorem multi_equiv_minimum {I J : Type*}
    [Fintype I] [DecidableEq I] [AddCommGroup I] [Fintype J] [DecidableEq J] [AddCommGroup J]
    (e : I ≃+ J) (m R L r : ℕ) (ε : ℝ) :
    multiMinimum (fun i j : I => i+j) m R L r ε =
    multiMinimum (fun i j : J => i+j) m R L r ε := by
  unfold multiMinimum
  refine congrArg sInf (Set.ext fun d => and_congr_left' ?_)
  exact ⟨multi_reindex e.toEquiv (fun i j => (map_add e i j).symm),
    multi_reindex e.symm.toEquiv (fun i j => (map_add e.symm i j).symm)⟩

/-- For a transitive exact merge on five records the modulus determines both
middle-rank exponents, independently of the acting group. -/
theorem record_five_exponents {I : Type*} [Fintype I] [DecidableEq I]
    {H : Type*} [Group H] [MulAction H I] {m : ℕ}
    (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
    (hI : Fintype.card I = 5) (hm : 2 ≤ m) :
    let M := fun R ε => multiMinimum D m R 1 0 ε
    let limit := fun R (x : ℝ) =>
      Tendsto (fun ε : ℝ => Real.log (M R ε : ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 x)
    (fiveObstruction m ↔ limit 2 2 ∧ limit 3 (4/3)) ∧
    (¬fiveObstruction m ↔ limit 2 (3/2) ∧ limit 3 1) := by
  letI := RecordMerge.recordGroup o D ht hD
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e : I ≃+ ZMod 5 := addEquivOfPrimeCardEq (p := 5)
    (by rw [Nat.card_eq_fintype_card, hI]) (by rw [Nat.card_eq_fintype_card, ZMod.card])
  have hM : (fun R ε => multiMinimum D m R 1 0 ε) =
      (fun R ε => multiMinimum (fun i j : ZMod 5 => i+j) m R 1 0 ε) :=
    funext fun R => funext fun ε => multi_equiv_minimum e m R 1 0 ε
  rw [hM]
  exact five_exponents hm

end TongWorld.ArithmeticCuts
