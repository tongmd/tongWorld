import TongWorld.DeficitExponent
import TongWorld.RecordClass

/-! # Precision of several products for transitive record merges -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {I : Type*} [Fintype I] [DecidableEq I] {R m L r s n : ℕ}

theorem multi_one_iff (D : I → I → I) (m d : ℕ) (ε : ℝ) :
    MultiFeasible D m 1 d ε ↔ MergeFeasible D m d ε := by
  constructor
  · rintro ⟨hd,a,b,c,A,G,E,ha,hg,he⟩
    exact ⟨hd,a 0,b 0,c 0,A,G,E,by simpa using ha,by simpa using hg,he⟩
  · rintro ⟨hd,a,b,c,A,G,E,ha,hg,he⟩
    exact ⟨hd,fun _ => a,fun _ => b,fun _ => c,A,G,E,by simpa using ha,by simpa using hg,he⟩

theorem multi_one_minimum (D : I → I → I) (m L r : ℕ) (ε : ℝ) :
    multiMinimum D m 1 L r ε = classMinimum D m L r ε := by
  simp only [multiMinimum,classMinimum,multi_one_iff]

variable {H : Type*} [Group H] [MulAction H I]
    (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
include ht hD

theorem record_multi_exact (hm : 2 ≤ m) :
    (∃ d, MultiFeasible D m R d 0) ↔ Fintype.card I ≤ R := by
  letI := RecordMerge.recordGroup o D ht hD
  exact multi_exact_iff I hm

theorem record_multi_limit (hR : 0 < R) (hn : Fintype.card I = R*n)
    (hm : 2 ≤ m) (hL : 0 < L) (hr : Nat.gcd (supportedOrder n m) L ∣ r) :
    Tendsto (fun ε : ℝ => Real.log (multiMinimum D m R L r ε:ℝ) /
      Real.log ε⁻¹) (𝓝[>] 0) (𝓝 ((n-1:ℕ):ℝ)) := by
  letI := RecordMerge.recordGroup o D ht hD
  exact multi_class_limit I hR hn hm hL hr

theorem record_deficit_limit (hs : 0 < s) (hn : 2 ≤ n) (hN : Fintype.card I = s*n)
    (hR : Fintype.card I - s ≤ R) (hl : R < Fintype.card I)
    (hm : 2 ≤ m) (hL : 0 < L) (hr : Nat.gcd n L ∣ r) :
    Tendsto (fun ε : ℝ => Real.log (multiMinimum D m R L r ε:ℝ) /
      Real.log ε⁻¹) (𝓝[>] 0) (𝓝 1) := by
  letI := RecordMerge.recordGroup o D ht hD
  exact deficit_limit I hs hn hN hR hl hm hL hr

end TongWorld.ArithmeticCuts
