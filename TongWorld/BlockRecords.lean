import TongWorld.BlockBinary
import TongWorld.BlockDivisor
import TongWorld.BlockRegimes
import TongWorld.WindowRecords
import TongWorld.MultiRecords

/-! # Prescribed denominators for exact transitive record merges -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {I : Type*} [Fintype I] [DecidableEq I] {R m M r s n p : ℕ}
    {H : Type*} [Group H] [MulAction H I]
    (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
include ht hD

/-- No cyclic labelling is required for the uniform upper bounds. -/
theorem record_block_prime (hp : p.Prime) (hd : p ∣ Fintype.card I)
    (he : p = 2 → 4 ∣ Fintype.card I) (hl : 6*Fintype.card I ≤ 7*R)
    (hR : R < Fintype.card I) (hM : 0 < M) (r : ℕ) :
    Tendsto (fun ε : ℝ => Real.log (multiMinimum D p R M r ε:ℝ) /
      Real.log ε⁻¹) (𝓝[>] 0) (𝓝 1) := by
  letI := RecordMerge.recordGroup o D ht hD
  exact (block_prime_growth I hp hd he hl hR hM r).2

theorem record_block_binary (hd : 4 ∣ Fintype.card I)
    (hl : 13*Fintype.card I ≤ 16*R) (hR : R < Fintype.card I) (hM : 0 < M) (r : ℕ) :
    Tendsto (fun ε : ℝ => Real.log (multiMinimum D 2 R M r ε:ℝ) /
      Real.log ε⁻¹) (𝓝[>] 0) (𝓝 1) := by
  letI := RecordMerge.recordGroup o D ht hD
  exact (block_binary_growth I hd hl hR hM r).2

theorem record_block_divisor (hs : 0 < s) (hn : 2 ≤ n) (hN : Fintype.card I = s*n)
    (hR : Fintype.card I-s ≤ R) (hl : R < Fintype.card I) (hm : 2 ≤ m) (hM : 0 < M)
    (hc : Nat.gcd (supportedOrder n m) M ∣ r) :
    Tendsto (fun ε : ℝ => Real.log (multiMinimum D m R M r ε:ℝ) /
      Real.log ε⁻¹) (𝓝[>] 0) (𝓝 1) := by
  letI := RecordMerge.recordGroup o D ht hD
  exact (block_divisor_growth I hs hn hN hR hl hm hM hc).2

theorem record_block_gap (hp : p.Prime) (hI : Fintype.card I = p)
    (hM : 0 < M) (hPM : p ∣ M) (hu : ¬ p ∣ r) (hr : 0 < R) (hl : 3*R < 2*p) :
    Tendsto (fun ε : ℝ => (multiMinimum D p R M r ε:ℝ) /
      (multiMinimum D p R 1 0 ε:ℝ)) (𝓝[>] 0) atTop := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [record_prime_minimum o D ht hD hI hp,record_prime_minimum o D ht hD hI hp]
  exact block_prime_gap hp (pow_one p).symm hM hPM hu hr hl

end TongWorld.ArithmeticCuts
