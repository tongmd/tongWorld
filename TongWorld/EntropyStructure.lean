import Mathlib

/-! # Entropy under deterministic observation
The theorem concerns genuinely summable discrete laws, with arbitrary index
types and finite entropy; it is not restricted to a finite alphabet. -/
namespace TongWorld
open scoped BigOperators

noncomputable def discreteEntropy {A : Type*} (p : A → ℝ) : ℝ :=
  ∑' a, Real.negMulLog (p a)

noncomputable def observationMass {A B : Type*} (p : A → ℝ) (f : A → B) (b : B) : ℝ :=
  ∑' a : f ⁻¹' {b}, p a

theorem observationMass_probability {A B : Type*} (p : A → ℝ) (f : A → B)
    (hp : ∀ a, 0 ≤ p a) (hs : HasSum p 1) :
    (∀ b, 0 ≤ observationMass p f b) ∧ HasSum (observationMass p f) 1 := by
  exact ⟨fun b => tsum_nonneg (fun a => hp a), hs.tsum_fiberwise f⟩

/-- Exact data processing for a deterministic observation of a discrete law.
The original entropy is summable; coarse entropy summability is a conclusion. -/
theorem discrete_observation_entropy {A B : Type*} (p : A → ℝ) (f : A → B)
    (hp : ∀ a, 0 ≤ p a) (hs : HasSum p 1)
    (hH : Summable (fun a => Real.negMulLog (p a))) :
    Summable (fun b => Real.negMulLog (observationMass p f b)) ∧
      discreteEntropy (observationMass p f) ≤ discreteEntropy p := by
  let q := observationMass p f
  have hq : ∀ b, 0 ≤ q b := fun b => tsum_nonneg (fun a => hp a)
  have hq1 : ∀ b, q b ≤ 1 := by
    intro b
    have h := Summable.tsum_subtype_le p (f ⁻¹' {b}) hp hs.summable
    simpa [q, observationMass, hs.tsum_eq] using h
  have hpq : ∀ a, p a ≤ q (f a) := by
    intro a
    exact (hs.summable.subtype (f ⁻¹' {f a})).le_tsum
      ⟨a, by simp⟩ (fun x _ => hp x)
  let c : A → ℝ := fun a => p a * (-Real.log (q (f a)))
  have hc0 : ∀ a, 0 ≤ c a := fun a => mul_nonneg (hp a)
    (neg_nonneg.mpr (Real.log_nonpos (hq _) (hq1 _)))
  have hcH : ∀ a, c a ≤ Real.negMulLog (p a) := by
    intro a
    rcases eq_or_lt_of_le (hp a) with ha | ha
    · simp [c, ← ha]
    · have hlog := Real.log_le_log ha (hpq a)
      have hm := mul_le_mul_of_nonneg_left hlog (hp a)
      dsimp [c, Real.negMulLog]
      nlinarith
  have hc : Summable c := Summable.of_nonneg_of_le hc0 hcH hH
  have hfiber (b : B) : (∑' a : f ⁻¹' {b}, c a) = Real.negMulLog (q b) := by
    have he : (fun a : f ⁻¹' {b} => c a) =
        (fun a : f ⁻¹' {b} => p a * (-Real.log (q b))) := by
      funext a
      have hfa : f a = b := a.property
      simp [c, hfa]
    rw [he, tsum_mul_right]
    change q b * (-Real.log (q b)) = _
    simp [Real.negMulLog]
  have hsum : HasSum (fun b => Real.negMulLog (q b)) (∑' a, c a) := by
    simpa only [hfiber] using hc.hasSum.tsum_fiberwise f
  refine ⟨hsum.summable, ?_⟩
  unfold discreteEntropy
  rw [hsum.tsum_eq]
  exact hc.tsum_le_tsum hcH hH

/-- Entropy of a finite independent pair is exactly additive, including zero
probability atoms. This supplies the independent-copy resource comparison. -/
theorem independent_entropy_add {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ b, q b = 1) :
    (∑ a, ∑ b, Real.negMulLog (p a * q b)) =
      (∑ a, Real.negMulLog (p a)) + ∑ b, Real.negMulLog (q b) := by
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hp, hq, one_mul, mul_one]

noncomputable def conditionalObservationEntropy {A B : Type*}
    (p : A → ℝ) (f : A → B) : ℝ :=
  ∑' a, p a * Real.log (observationMass p f (f a) / p a)

/-- The exact entropy chain rule for deterministic observation, valid for an
arbitrary summable discrete probability law of finite entropy. Zero atoms are
handled explicitly and no conditional probability at a null event is needed. -/
theorem observation_entropy_chain_rule {A B : Type*} (p : A → ℝ) (f : A → B)
    (hp : ∀ a, 0 ≤ p a) (hs : HasSum p 1)
    (hH : Summable (fun a => Real.negMulLog (p a))) :
    0 ≤ conditionalObservationEntropy p f ∧
      discreteEntropy p = discreteEntropy (observationMass p f) +
        conditionalObservationEntropy p f := by
  let q := observationMass p f
  have hq : ∀ b, 0 ≤ q b := fun b => tsum_nonneg (fun a => hp a)
  have hq1 : ∀ b, q b ≤ 1 := by
    intro b
    simpa [q, observationMass, hs.tsum_eq] using
      Summable.tsum_subtype_le p (f ⁻¹' {b}) hp hs.summable
  have hpq : ∀ a, p a ≤ q (f a) := by
    intro a
    exact (hs.summable.subtype (f ⁻¹' {f a})).le_tsum
      ⟨a, by simp⟩ (fun x _ => hp x)
  let c : A → ℝ := fun a => p a * (-Real.log (q (f a)))
  have hc0 : ∀ a, 0 ≤ c a := fun a => mul_nonneg (hp a)
    (neg_nonneg.mpr (Real.log_nonpos (hq _) (hq1 _)))
  have hcH : ∀ a, c a ≤ Real.negMulLog (p a) := by
    intro a
    rcases eq_or_lt_of_le (hp a) with ha | ha
    · simp [c, ← ha]
    · have hm := mul_le_mul_of_nonneg_left (Real.log_le_log ha (hpq a)) (hp a)
      dsimp [c, Real.negMulLog]
      nlinarith
  have hc : Summable c := Summable.of_nonneg_of_le hc0 hcH hH
  have hfiber (b : B) : (∑' a : f ⁻¹' {b}, c a) = Real.negMulLog (q b) := by
    have he : (fun a : f ⁻¹' {b} => c a) =
        (fun a : f ⁻¹' {b} => p a * (-Real.log (q b))) := by
      funext a
      have hfa : f a = b := a.property
      simp [c, hfa]
    rw [he, tsum_mul_right]
    change q b * (-Real.log (q b)) = _
    simp [Real.negMulLog]
  have hsum : HasSum (fun b => Real.negMulLog (q b)) (∑' a, c a) := by
    simpa only [hfiber] using hc.hasSum.tsum_fiberwise f
  have hterm (a : A) : p a * Real.log (q (f a) / p a) =
      Real.negMulLog (p a) - c a := by
    rcases eq_or_lt_of_le (hp a) with ha | ha
    · simp [c, ← ha]
    · rw [Real.log_div (lt_of_lt_of_le ha (hpq a)).ne' ha.ne']
      simp [Real.negMulLog, c]
      ring
  have he : conditionalObservationEntropy p f = discreteEntropy p - discreteEntropy q := by
    unfold conditionalObservationEntropy
    change (∑' a, p a * Real.log (q (f a) / p a)) = _
    simp_rw [hterm]
    rw [hH.tsum_sub hc]
    change discreteEntropy p - (∑' a, c a) = _
    rw [← hsum.tsum_eq]
    rfl
  constructor
  · rw [he]
    exact sub_nonneg.mpr (discrete_observation_entropy p f hp hs hH).2
  · rw [he]
    ring

end TongWorld
