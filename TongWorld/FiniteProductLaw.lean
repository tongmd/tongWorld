import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-! Finite independent experiment laws, with actual normalization and cylinder
probabilities. These lemmas are used to derive an operational score gap rather
than postulating it. -/
namespace TongWorld.TemporalSelection
open scoped BigOperators

noncomputable def productMass {V A : Type*} [Fintype V]
    (p : V → A → ℝ) (x : V → A) : ℝ := ∏ v, p v (x v)

theorem productMass_nonneg {V A : Type*} [Fintype V]
    (p : V → A → ℝ) (hp : ∀ v a, 0 ≤ p v a) (x : V → A) :
    0 ≤ productMass p x := by
  exact Finset.prod_nonneg (fun v _ => hp v (x v))

theorem productMass_sum {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (p : V → A → ℝ) (hp : ∀ v, ∑ a, p v a = 1) :
    ∑ x : V → A, productMass p x = 1 := by
  unfold productMass
  rw [← Fintype.prod_sum (fun (v : V) (a : A) => p v a)]
  simp [hp]

noncomputable def cylinderMass {V A : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq A] (p : V → A → ℝ) (s : Finset V) (a : V → A)
    (x : V → A) : ℝ :=
  ∏ v, if v ∈ s then (if x v = a v then p v (x v) else 0) else p v (x v)

theorem cylinderMass_eq {V A : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq A] (p : V → A → ℝ) (s : Finset V) (a x : V → A) :
    cylinderMass p s a x =
      if (∀ v ∈ s, x v = a v) then productMass p x else 0 := by
  classical
  by_cases h : ∀ v ∈ s, x v = a v
  · simp only [if_pos h, cylinderMass, productMass]
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : v ∈ s
    · simp [hv, h v hv]
    · simp [hv]
  · simp only [if_neg h, cylinderMass]
    push_neg at h
    obtain ⟨v, hv, hne⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp [hv, hne]

theorem productMass_cylinder {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (p : V → A → ℝ)
    (hp : ∀ v, ∑ a, p v a = 1) (s : Finset V) (a : V → A) :
    (∑ x : V → A, if (∀ v ∈ s, x v = a v) then productMass p x else 0) =
      ∏ v ∈ s, p v (a v) := by
  classical
  simp_rw [← cylinderMass_eq]
  unfold cylinderMass
  rw [← Fintype.prod_sum (fun (v : V) (x : A) =>
    if v ∈ s then (if x = a v then p v x else 0) else p v x)]
  have hlocal : ∀ v, (∑ x : A,
      if v ∈ s then (if x = a v then p v x else 0) else p v x) =
      if v ∈ s then p v (a v) else 1 := by
    intro v
    by_cases hv : v ∈ s
    · simp [hv]
    · simp [hv, hp]
  simp_rw [hlocal]
  simp

theorem weighted_bad_event_bound {A : Type*} [Fintype A]
    (p value : A → ℝ) (bad : A → Prop) [DecidablePred bad]
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (t : ℝ) (hvalue : ∀ a, value a ≤ 1)
    (hbad : ∀ a, bad a → value a ≤ t) :
    ∑ a, p a * value a ≤
      1 - (1 - t) * ∑ a, if bad a then p a else 0 := by
  have h : (∑ a, p a * value a) ≤
      ∑ a, (p a - (1 - t) * (if bad a then p a else 0)) := by
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : bad a
    · simp only [if_pos ha]
      nlinarith [mul_le_mul_of_nonneg_left (hbad a ha) (hp a)]
    · simp only [if_neg ha, mul_zero, sub_zero]
      simpa using mul_le_mul_of_nonneg_left (hvalue a) (hp a)
  calc
    _ ≤ _ := h
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]

end TongWorld.TemporalSelection
