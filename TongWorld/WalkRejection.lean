import TongWorld.PairOrbitWalk
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Independent rejection sampling from a pair law

Enumerate finite rejected prefixes and the next, accepted, pair. Summing
over all possible prefix lengths gives the conditional output distribution
and the expected number of attempts. For the repeatability test we charge
one word of length L per attempt, since the initial target v is supplied.
-/

namespace TongWorld.RecordTest

open TemporalSelection
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {Q : PairLaw X} {v u : X}

/-- Probability of exactly k independent rejections followed by (u,y).
Each trial starts afresh from the same input v. -/
def firstHit (Q : PairLaw X) (v u : X) (k : ℕ) (y : X) : ℝ :=
  (∑ w : Fin k → X × X, if ∀ i, (w i).1 ≠ u then
    ∏ i, (Q v (w i).1 (w i).2 : ℝ) else 0) * (Q v u y : ℝ)

private theorem failure_mass (hq : IsJoint Q) (v u : X) :
    successMass (fun z : X × X => (Q v z.1 z.2 : ℝ)) (fun z => z.1 ≠ u) =
      1 - (mass Q v u : ℝ) := by
  rw [successMass, Fintype.sum_prod_type]
  have hrow (x : X) :
      (∑ y, if x ≠ u then (Q v x y : ℝ) else 0) =
      (mass Q v x : ℝ) - (if x = u then (mass Q v x : ℝ) else 0) := by
    by_cases h : x = u <;> simp [h, mass]
  simp only [hrow, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← Rat.cast_sum, hq.2 v, Rat.cast_one]

theorem firstHit_geometric (hq : IsJoint Q) (v u : X) (k : ℕ) (y : X) :
    firstHit Q v u k y = (1 - (mass Q v u : ℝ))^k * (Q v u y : ℝ) := by
  unfold firstHit
  rw [independent_all_success (fun z : X × X => (Q v z.1 z.2 : ℝ))
    (fun z => z.1 ≠ u), failure_mass hq]

private theorem failure_bounds (hq : IsJoint Q) (hp : 0 < mass Q v u) :
    0 ≤ 1 - (mass Q v u : ℝ) ∧ 1 - (mass Q v u : ℝ) < 1 := by
  constructor
  · rw [← failure_mass hq]
    apply Finset.sum_nonneg
    intro z _
    split
    · change 0 ≤ (Q v z.1 z.2 : ℝ)
      exact_mod_cast hq.1 v z.1 z.2
    · exact le_rfl
  · exact sub_lt_self _ (by exact_mod_cast hp)

private theorem stopping_mass (hq : IsJoint Q) (v u : X) (k : ℕ) :
    (∑ y, firstHit Q v u k y) = (1 - (mass Q v u : ℝ))^k * (mass Q v u : ℝ) := by
  simp only [firstHit_geometric hq, ← Finset.mul_sum, ← Rat.cast_sum, mass]

/-- Positive acceptance probability gives almost sure termination. -/
theorem firstHit_total (hq : IsJoint Q) (hp : 0 < mass Q v u) :
    HasSum (fun k => ∑ y, firstHit Q v u k y) 1 := by
  obtain ⟨hn,hl⟩ := failure_bounds hq hp
  have he := (hasSum_geometric_of_lt_one hn hl).mul_right (mass Q v u : ℝ)
  rw [sub_sub_cancel, inv_mul_cancel₀ (by exact_mod_cast hp.ne')] at he
  exact he.congr_fun (stopping_mass hq v u)

/-- The first accepted output has exactly the conditional law. -/
theorem firstHit_output (hq : IsJoint Q) (hp : 0 < mass Q v u) (y : X) :
    HasSum (fun k => firstHit Q v u k y) (cond Q v u y : ℝ) := by
  obtain ⟨hn,hl⟩ := failure_bounds hq hp
  have he := (hasSum_geometric_of_lt_one hn hl).mul_right (Q v u y : ℝ)
  rw [sub_sub_cancel, inv_mul_eq_div] at he
  rw [cond, Rat.cast_div]
  exact he.congr_fun (fun k => firstHit_geometric hq v u k y)

/-- Count the accepted attempt as well as all rejected ones. -/
theorem expected_trials (hq : IsJoint Q) (hp : 0 < mass Q v u) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * ∑ y, firstHit Q v u k y) (1 / (mass Q v u : ℝ)) := by
  obtain ⟨hn,hl⟩ := failure_bounds hq hp
  have hnorm : ‖1 - (mass Q v u : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg hn]; exact hl
  have he := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm).mul_right (mass Q v u : ℝ)
  have hp' : (mass Q v u : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [sub_sub_cancel, show (1 : ℕ) + 1 = 2 by rfl,
    show 1 / (mass Q v u : ℝ)^2 * mass Q v u = 1 / (mass Q v u : ℝ) by field_simp; ring] at he
  apply he.congr_fun
  intro k
  rw [stopping_mass hq, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, mul_assoc]

/-- Draw the order once per accepted output, independently of all attempts. -/
def fairFirstHit (Q : PairLaw X) (u v : X) (k : ℕ) (y : X) : ℝ :=
  (firstHit Q v u k y + firstHit Q u v k y) / 2

theorem fairFirstHit_output (hq : IsJoint Q)
    (hp : 0 < mass Q v u) (hp' : 0 < mass Q u v) (y : X) :
    HasSum (fun k => fairFirstHit Q u v k y) (fair Q u v y : ℝ) := by
  unfold fair
  push_cast
  exact ((firstHit_output hq hp y).add (firstHit_output hq hp' y)).div_const 2

/-- Number of rejected attempts in one trial with independent fair order. -/
def fairWait (Q : PairLaw X) (u v : X) (k : ℕ) : ℝ := ∑ y, fairFirstHit Q u v k y

private theorem fairWait_eq (Q : PairLaw X) (u v : X) (k : ℕ) :
    fairWait Q u v k = ((∑ y, firstHit Q v u k y) + (∑ y, firstHit Q u v k y)) / 2 := by
  rw [fairWait]
  simp only [fairFirstHit, ← Finset.sum_div, Finset.sum_add_distrib]

private theorem fairWait_law (hq : IsJoint Q)
    (hp : 0 < mass Q v u) (hp' : 0 < mass Q u v) :
    (0 ≤ fairWait Q u v) ∧ HasSum (fairWait Q u v) 1 := by
  constructor
  · intro k
    change 0 ≤ fairWait Q u v k
    rw [fairWait_eq, stopping_mass hq, stopping_mass hq]
    have hn := (failure_bounds hq hp).1
    have hn' := (failure_bounds hq hp').1
    positivity
  · have h := ((firstHit_total hq hp).add (firstHit_total hq hp')).div_const 2
    rw [show ((1:ℝ) + 1)/2 = 1 by norm_num] at h
    exact h.congr_fun (fairWait_eq Q u v)

private theorem fair_expected (hq : IsJoint Q)
    (hp : 0 < mass Q v u) (hp' : 0 < mass Q u v) :
    HasSum (fun k : ℕ => ((k:ℝ)+1) * fairWait Q u v k)
      ((1 / (mass Q v u : ℝ) + 1 / (mass Q u v : ℝ)) / 2) := by
  apply (((expected_trials hq hp).add (expected_trials hq hp')).div_const 2).congr_fun
  intro k
  rw [fairWait_eq, ← mul_div_assoc, mul_add]

private theorem two_trials {p q : ℕ → ℝ} {a b : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (tp : HasSum p 1) (tq : HasSum q 1)
    (ep : HasSum (fun k : ℕ => ((k:ℝ)+1)*p k) a)
    (eq : HasSum (fun k : ℕ => ((k:ℝ)+1)*q k) b) (L : ℕ) :
    HasSum (fun k : ℕ × ℕ =>
      (((k.1:ℝ)+1) + ((k.2:ℝ)+1)) * L * (p k.1 * q k.2)) ((a+b)*L) := by
  have e₁ := ep.mul tq (ep.summable.mul_of_nonneg tq.summable
    (fun k => mul_nonneg (by positivity) (hp k)) hq)
  have e₂ := tp.mul eq (tp.summable.mul_of_nonneg eq.summable hp
    (fun k => mul_nonneg (by positivity) (hq k)))
  rw [mul_one] at e₁
  rw [one_mul] at e₂
  apply ((e₁.add e₂).mul_right (L:ℝ)).congr_fun
  intro k
  ring

/-- Expected number of elementary steps in two independent repeats.
Both trial counts are summed against their product law. -/
def twoRepeatSteps (Q : PairLaw X) (u v : X) (L : ℕ) : ℝ :=
  ∑' k : ℕ × ℕ, (((k.1:ℝ)+1) + ((k.2:ℝ)+1)) * L *
    (fairWait Q u v k.1 * fairWait Q u v k.2)

theorem two_repeat_steps_eq (hq : IsJoint Q)
    (hp : 0 < mass Q v u) (hp' : 0 < mass Q u v) (L : ℕ) :
    twoRepeatSteps Q u v L =
      (1 / (mass Q v u : ℝ) + 1 / (mass Q u v : ℝ)) * L := by
  obtain ⟨h,t⟩ := fairWait_law hq hp hp'
  have e := fair_expected hq hp hp'
  exact (two_trials h h t t e e L).tsum_eq.trans (by ring)

private theorem inverse_mass_bound {p n : ℚ} (hn : 0 < n)
    (hp : 1 / n - 1 / (128*n) ≤ p) :
    0 < p ∧ 1 / (p:ℝ) ≤ 128/127 * (n:ℝ) := by
  have he : 1 / n - 1 / (128*n) = 127 / (128*n) := by field_simp; ring
  rw [he] at hp
  refine ⟨lt_of_lt_of_le (by positivity) hp, ?_⟩
  have h := one_div_le_one_div_of_le (by positivity) hp
  have hu : 1 / p ≤ 128/127 * n := h.trans_eq (by field_simp)
  have hcast := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hcast
  exact hcast

/-- At the prescribed tolerance, both repetitions together use at most
(256/127) n L elementary walk steps in expectation. -/
theorem two_repeat_steps (hq : IsJoint Q)
    (hm : ∀ v u, 1 / (Fintype.card X : ℚ) - 1 / (128 * Fintype.card X) ≤ mass Q v u)
    (u v : X) (L : ℕ) :
    twoRepeatSteps Q u v L ≤ (256/127:ℝ) * Fintype.card X * L := by
  letI : Nonempty X := ⟨u⟩
  have hn : 0 < (Fintype.card X : ℚ) := by positivity
  obtain ⟨hp,h⟩ := inverse_mass_bound hn (hm v u)
  obtain ⟨hp',h'⟩ := inverse_mass_bound hn (hm u v)
  rw [two_repeat_steps_eq hq hp hp']
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast at h h'
  linarith only [h,h']

end
end TongWorld.RecordTest
