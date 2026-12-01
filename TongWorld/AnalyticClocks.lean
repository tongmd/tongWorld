import TongWorld.ClockStructure

/-! # Continuous multiplicative calibration on the attenuation semigroup -/
namespace TongWorld
open Set

private theorem continuous_nonnegative_additive_linear (f : ℝ → ℝ)
    (hc : ContinuousOn f (Ici 0))
    (ha : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) :
    ∀ x, 0 ≤ x → f x = f 1 * x := by
  have h0 : f 0 = 0 := by have := ha 0 0 le_rfl le_rfl; simpa using this
  let p : ℝ → ℝ := fun x => max x 0
  have hp (x : ℝ) : 0 ≤ p x := le_max_right _ _
  have hid (x : ℝ) : p x - p (-x) = x := by
    dsimp [p]
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  let g : ℝ →+ ℝ :=
    { toFun := fun x => f (p x) - f (p (-x))
      map_zero' := by simp [p]
      map_add' := by
        intro x y
        have he : p (x + y) + (p (-x) + p (-y)) =
            p (-(x + y)) + (p x + p y) := by linarith [hid x, hid y, hid (x+y)]
        have hh := congrArg f he
        rw [ha _ _ (hp _) (add_nonneg (hp _) (hp _)),
          ha _ _ (hp _) (add_nonneg (hp _) (hp _)),
          ha _ _ (hp _) (hp _), ha _ _ (hp _) (hp _)] at hh
        change f (p (x+y)) - f (p (-(x+y))) =
          (f (p x) - f (p (-x))) + (f (p y) - f (p (-y)))
        linarith }
  have hpc : Continuous p := continuous_id.max continuous_const
  have hg : Continuous g :=
    (hc.comp_continuous hpc (fun x => hp x)).sub
      (hc.comp_continuous (hpc.comp continuous_neg) (fun x => hp (-x)))
  intro x hx
  have h := map_real_smul g hg x (1 : ℝ)
  change f (p (x * 1)) - f (p (-(x * 1))) =
    x * (f (p 1) - f (p (-1))) at h
  simp only [mul_one] at h
  have hp1 : p 1 = 1 := by norm_num [p]
  have hpn1 : p (-1) = 0 := by norm_num [p]
  rw [show p x = x from max_eq_left hx,
    show p (-x) = 0 from max_eq_right (by linarith), hp1, hpn1, h0] at h
  linarith

/-- The multiplicative law on the actual attenuation domain `(0,1]`, together
with continuity there, forces a logarithmic calibration. No extension of the
functional equation outside that domain is assumed. -/
theorem continuous_multiplicative_clock_logarithmic (f : ℝ → ℝ)
    (hc : ContinuousOn f (Ioc 0 1))
    (hm : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1,
      f (r * s) = f r + f s) :
    ∀ r ∈ Ioc (0 : ℝ) 1,
      f r = -f (Real.exp (-1)) * Real.log r := by
  let g : ℝ → ℝ := fun x => f (Real.exp (-x))
  have he (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hgc : ContinuousOn g (Ici 0) :=
    hc.comp (Real.continuous_exp.comp continuous_neg).continuousOn (fun x hx => he x hx)
  have hga : ∀ x y, 0 ≤ x → 0 ≤ y → g (x+y) = g x + g y := by
    intro x y hx hy
    dsimp [g]
    rw [neg_add, Real.exp_add]
    exact hm _ (he x hx) _ (he y hy)
  intro r hr
  have hl : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2)
  have h := continuous_nonnegative_additive_linear g hgc hga (-Real.log r) hl
  dsimp [g] at h
  rw [neg_neg, Real.exp_log hr.1] at h
  linarith

/-- Positive calibration at one strict attenuation fixes the positive orientation. -/
theorem positive_multiplicative_clock_scale (f : ℝ → ℝ)
    (hc : ContinuousOn f (Ioc 0 1))
    (hm : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1,
      f (r*s) = f r + f s)
    (hp : 0 < f (Real.exp (-1))) :
    ∃ k : ℝ, 0 < k ∧ ∀ r ∈ Ioc (0 : ℝ) 1, f r = -k * Real.log r :=
  ⟨f (Real.exp (-1)), hp, continuous_multiplicative_clock_logarithmic f hc hm⟩

end TongWorld
