import TongWorld.NineteenSplit
import TongWorld.FullTransfer

/-! # Progressions with the full numerator for general correction moduli -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {n p e R m M r : ℕ} [NeZero n]

theorem full_period_source (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hh : 2*R ≤ n) (hs : R ≤ 10 ∨ 3*R ≤ n+5) :
    ClassGrowth n p R p 1 n := by
  have hg := nineteen_split hp hn hr (by omega) (by omega) hp.pos 1
  rw [if_pos ⟨dvd_rfl,hp.not_dvd_one⟩,show splitLevel n R = n by unfold splitLevel; omega] at hg
  exact hg

/-- All powers of the common prime are allowed on a progression of units. -/
theorem full_period_units (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hh : 2*R ≤ n) (hs : R ≤ 10 ∨ 3*R ≤ n+5)
    (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n m R M r n :=
  full_unit_transfer hp hr (by omega) (full_period_source hp hn hr hh hs) hm hd hM hL hu

theorem full_period_classes (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hh : 2*R ≤ n) (hs : R ≤ 10 ∨ 3*R ≤ n+5)
    (hm : 2 ≤ m) (hM : 0 < M) (r : ℕ)
    (hv : n = p ∨ ¬ p^2 ∣ m ∨ ¬ p^2 ∣ M) :
    ClassGrowth n m R M r (if p ∣ m ∧ p ∣ M ∧ ¬ p ∣ r then n else cycleLevel n m R) :=
  full_unit_classes hp hn hr (by omega) (full_period_source hp hn hr hh hs) hm hM r hv

theorem full_period_forced (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hh : 2*R ≤ n) (hs : R ≤ 10 ∨ 3*R ≤ n+5) (hm : 2 ≤ m) (hd : p ∣ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε :=
  full_unit_forced hp hr (by omega) (full_period_source hp hn hr hh hs) hm hd

variable {I : Type*} [Fintype I] [DecidableEq I] {H : Type*} [Group H] [MulAction H I]

theorem record_full_period (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
    (hI : Fintype.card I = n) (hn : n.Prime) (hr : 0 < R)
    (hh : 2*R ≤ n) (hs : R ≤ 10 ∨ 3*R ≤ n+5) (hm : 2 ≤ m) (hM : 0 < M) (r : ℕ) :
    let L := if n ∣ m ∧ n ∣ M ∧ ¬ n ∣ r then n else cycleLevel n m R
    let U := multiMinimum D m R M r
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (U ε:ℝ)^R * ε^L ∧ (U ε:ℝ)^R * ε^L ≤ B) ∧
    Tendsto (fun ε : ℝ => Real.log (U ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 ((L:ℝ)/R)) :=
  record_full_unit_classes o D ht hD hI hn hr (by omega)
    (full_period_source hn (pow_one n).symm hr hh hs) hm hM r

end TongWorld.ArithmeticCuts
