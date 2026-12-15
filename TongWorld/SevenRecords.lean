import TongWorld.SevenExponent
import TongWorld.FiveRecords

/-! # The three denominator profiles for exact merges of seven records -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

/-- The rank-two limit detects one set of prime factors, and the other
three middle ranks detect a strictly smaller set. -/
def SevenLimits (M : ℕ → ℝ → ℕ) (m : ℕ) : Prop :=
  let limit := fun R (x : ℝ) =>
    Tendsto (fun ε : ℝ => Real.log (M R ε : ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 x)
  (sevenLow m ↔ limit 2 3) ∧ (¬sevenLow m ↔ limit 2 (5/2)) ∧
  (sevenHigh m ↔ limit 3 2 ∧ limit 4 (3/2) ∧ limit 5 (6/5)) ∧
  (¬sevenHigh m ↔ limit 3 (4/3) ∧ limit 4 1 ∧ limit 5 1)

theorem seven_exponents {m : ℕ} (hm : 2 ≤ m) :
    SevenLimits (fun R ε => multiMinimum (fun i j : ZMod 7 => i+j) m R 1 0 ε) m := by
  unfold SevenLimits
  intro limit
  have h₂ : ¬(limit 2 3 ∧ limit 2 (5/2)) := by
    rintro ⟨h,h'⟩
    have := tendsto_nhds_unique h h'
    norm_num at this
  have h₃ : ¬(limit 3 2 ∧ limit 3 (4/3)) := by
    rintro ⟨h,h'⟩
    have := tendsto_nhds_unique h h'
    norm_num at this
  have hL (h : sevenLow m) : limit 2 3 := by simpa [limit] using ((seven_two hm).1 h).2
  have hL' (h : ¬sevenLow m) : limit 2 (5/2) := by simpa [limit] using ((seven_two hm).2 h).2
  have hH (h : sevenHigh m) : limit 3 2 ∧ limit 4 (3/2) ∧ limit 5 (6/5) := by
    obtain ⟨_,a,b,c⟩ := seven_exceptional hm h
    refine ⟨?_,?_,?_⟩
    · simpa only [show ((6:ℕ):ℝ) / (3:ℕ) = 2 by norm_num] using a.2
    · simpa only [show ((6:ℕ):ℝ) / (4:ℕ) = 3/2 by norm_num] using b.2
    · simpa [limit] using c.2
  have hH' (h : ¬sevenHigh m) : limit 3 (4/3) ∧ limit 4 1 ∧ limit 5 1 := by
    obtain ⟨a,b,c⟩ := seven_ordinary hm h
    exact ⟨by simpa [limit] using a.2,by simpa [limit] using b.2,by simpa [limit] using c.2⟩
  exact ⟨⟨hL, fun h => Classical.byContradiction fun hn => h₂ ⟨h,hL' hn⟩⟩,
    ⟨hL', fun h hn => h₂ ⟨hL hn,h⟩⟩,
    ⟨hH, fun h => Classical.byContradiction fun hn => h₃ ⟨h.1,(hH' hn).1⟩⟩,
    ⟨hH', fun h hn => h₃ ⟨(hH hn).1,h.1⟩⟩⟩

/-- Both arithmetic tests can be recovered from exponents on a transitive
exact merge of seven records. No faithfulness of the action is required. -/
theorem record_seven_exponents {I : Type*} [Fintype I] [DecidableEq I]
    {H : Type*} [Group H] [MulAction H I] {m : ℕ}
    (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
    (hI : Fintype.card I = 7) (hm : 2 ≤ m) :
    SevenLimits (fun R ε => multiMinimum D m R 1 0 ε) m := by
  letI := RecordMerge.recordGroup o D ht hD
  letI : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let e : I ≃+ ZMod 7 := addEquivOfPrimeCardEq (p := 7)
    (by rw [Nat.card_eq_fintype_card, hI]) (by rw [Nat.card_eq_fintype_card, ZMod.card])
  have hM : (fun R ε => multiMinimum D m R 1 0 ε) =
      (fun R ε => multiMinimum (fun i j : ZMod 7 => i+j) m R 1 0 ε) :=
    funext fun R => funext fun ε => multi_equiv_minimum e m R 1 0 ε
  rw [hM]
  exact seven_exponents hm

end TongWorld.ArithmeticCuts
