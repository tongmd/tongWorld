import TongWorld.PencilGrowth
import TongWorld.SeedPrime
import TongWorld.WindowRecords

/-! # Exact class exponents for a linear range of ranks -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {n p t R m M r : ℕ} [NeZero n]

/-- A single power of p in the correction modulus suffices to separate
the unit and nonunit progressions, however large the modulus M. -/
theorem pencil_simple_classes (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hb : 3*R ≤ n+2) (hm : 2 ≤ m) (hs : ¬ p^2 ∣ m) (hM : 0 < M) (r : ℕ) :
    ClassGrowth n m R M r
      (if p ∣ m ∧ p ∣ M ∧ ¬ p ∣ r then n else cycleLevel n m R) := by
  split_ifs with h
  · exact pencil_growth hp hn hr hb hm h.1 hM h.2.1 h.2.2
  exact seed_primary_growth hp hn hm hs (by omega) (by omega) hM h

/-- At prime order neither modulus has to be squarefree. -/
theorem pencil_prime_classes (hn : n.Prime) (hr : 2 ≤ R) (hb : 3*R ≤ n+2)
    (hm : 2 ≤ m) (hM : 0 < M) (r : ℕ) :
    ClassGrowth n m R M r
      (if n ∣ m ∧ n ∣ M ∧ ¬ n ∣ r then n else cycleLevel n m R) := by
  split_ifs with h
  · exact pencil_growth hn (pow_one n).symm hr hb hm h.1 hM h.2.1 h.2.2
  exact seed_prime_order hn hm (by omega) (by omega) hM h

/-- In characteristic p the two exponents differ by exactly one. -/
theorem pencil_char_classes (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hb : 3*R ≤ n+2) (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p R M r (if p ∣ M ∧ ¬ p ∣ r then n else n-R) := by
  split_ifs with hu
  · exact pencil_growth hp hn hr hb hp.two_le dvd_rfl hM hu.1 hu.2
  rw [← max_eq_right (by omega : R ≤ n-R)]
  exact seed_char_growth hp hn (by omega) (by omega) hM hu

theorem record_pencil_classes {R : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {H : Type*} [Group H] [MulAction H I] (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
    (hI : Fintype.card I = p) (hp : p.Prime) (hr : 2 ≤ R) (hn : 3*R ≤ p+2)
    (hm : 2 ≤ m) (hM : 0 < M) (r : ℕ) :
    let L := if p ∣ m ∧ p ∣ M ∧ ¬ p ∣ r then p else cycleLevel p m R
    let U := multiMinimum D m R M r
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (U ε:ℝ)^R * ε^L ∧ (U ε:ℝ)^R * ε^L ≤ B) ∧
    Tendsto (fun ε : ℝ => Real.log (U ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 ((L:ℝ)/R)) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [record_prime_minimum o D ht hD hI hp]
  exact pencil_prime_classes hp hr hn hm hM r

end TongWorld.ArithmeticCuts
