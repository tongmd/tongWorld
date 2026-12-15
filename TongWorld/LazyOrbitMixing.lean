import TongWorld.LazyOrbit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Chebyshev

/-! # Quantitative mixing for the lazy button walk

A cut argument bounds the oscillation by the sum of squared increments.
The variance bound by one quarter of the squared range then compensates
for the factor lost by Jensen's inequality in the lazy step. This proves
the exponential rate directly, without a spectral hypothesis.
-/

namespace TongWorld.LazyOrbit

open scoped Classical
noncomputable section

variable {I X : Type*} [Fintype I] [Fintype X] (σ : I → Equiv.Perm X)

/-- Sum of squared forward differences, counting each button once per vertex. -/
def energy (f : X → ℝ) : ℝ := ∑ x, ∑ i, (f (σ i x) - f x)^2

/-- Each strict sublevel cut has a forward exit. Charging the initial
vertex of each exit once gives a path estimate without choosing paths. -/
private theorem cut_bound (hc : Connected σ) (f : X → ℝ) (a b : X)
    (t : ℝ) (ht : 0 ≤ t) :
    2*t*(f b - f a) ≤ energy σ f + Fintype.card X * t^2 := by
  let cost (x : X) := (∑ i, (f (σ i x) - f x)^2) + t^2
  have hnn (x : X) : 0 ≤ cost x :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  let below (x : X) := Finset.univ.filter fun y => f y < f x
  have hmem (x y : X) : y ∈ below x ↔ f y < f x := by simp [below]
  let charge (x : X) := ∑ y ∈ below x, cost y
  have good (x : X) : 2*t*(f x - f a) ≤ charge x := by
    by_contra! hx
    let bad := Finset.univ.filter fun y => charge y < 2*t*(f y - f a)
    obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image bad f
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have hbad := (Finset.mem_filter.mp hu).2
    have ha : f a < f u := by
      by_contra! h
      have he := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 2*t by positivity) (sub_nonpos.mpr h)
      exact (not_lt.mpr (he.trans (Finset.sum_nonneg fun y _ => hnn y))) hbad
    have exit : ∃ i y, f y < f u ∧ f u ≤ f (σ i y) := by
      by_contra! h
      exact lt_irrefl (f u) (hc {y | f y < f u} ⟨a,ha⟩ h u)
    obtain ⟨i,y,hy,he⟩ := exit
    have hygood : 2*t*(f y - f a) ≤ charge y := by
      by_contra! hn
      exact (not_le.mpr hy) (hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    have hstep : 2*t*(f u - f y) ≤ cost y := by
      have hs := Finset.single_le_sum
        (f := fun j => (f (σ j y) - f y)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      unfold cost
      dsimp only at hs
      linarith only [hs, mul_le_mul_of_nonneg_left he ht, sq_nonneg (f (σ i y) - f y - t)]
    have hsub : insert y (below y) ⊆ below u := by
      intro z hz
      rw [hmem]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hy
      · exact lt_trans ((hmem _ _).mp hz) hy
    have hcharge : cost y + charge y ≤ charge u := by
      unfold charge
      rw [← Finset.sum_insert (show y ∉ below y by simp [hmem])]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hnn z)
    linarith only [hcharge, hstep, hygood, hbad]
  refine (good b).trans ?_
  calc
    charge b ≤ ∑ x, cost x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => hnn z)
    _ = _ := by simp only [cost, energy, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]

theorem oscillation_sq (hc : Connected σ) (f : X → ℝ) (a b : X) (hab : f a ≤ f b) :
    (f b - f a)^2 ≤ Fintype.card X * energy σ f := by
  letI : Nonempty X := ⟨a⟩
  have hm : 0 < (Fintype.card X : ℝ) := by positivity
  have h := cut_bound σ hc f a b ((f b - f a) / Fintype.card X)
    (div_nonneg (sub_nonneg.mpr hab) hm.le)
  have hm' := mul_le_mul_of_nonneg_left h hm.le
  generalize ht : (f b - f a) / (Fintype.card X : ℝ) = t at hm'
  have he : (Fintype.card X : ℝ) * t = f b - f a := ht ▸ mul_div_cancel₀ _ hm.ne'
  linarith only [hm', congrArg (fun z => z^2) he,
    congrArg (fun z => z*(f b - f a)) he]

/-- A mean-zero function has at most a quarter of its squared range
as its mean square. The resulting gap uses only connectivity. -/
theorem poincare [Nonempty X] (hc : Connected σ) (f : X → ℝ) (hf : ∑ x, f x = 0) :
    4 * (∑ x, (f x)^2) ≤ (Fintype.card X : ℝ)^2 * energy σ f := by
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have pt (x : X) : 4*(f x)^2 ≤ (f b - f a)^2 + (4*(f a + f b))*f x := by
    have h := mul_nonneg (sub_nonneg.mpr (ha x (Finset.mem_univ _)))
      (sub_nonneg.mpr (hb x (Finset.mem_univ _)))
    nlinarith only [h, sq_nonneg (f a + f b)]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pt x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hf, mul_zero,
    add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  refine he.trans ?_
  rw [sq (Fintype.card X : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (oscillation_sq σ hc f a b (ha b (Finset.mem_univ _)))
    (by positivity)

variable [Nonempty I]

omit [Fintype X] in
private theorem local_dissipation (f : X → ℝ) (x : X) :
    8 * (Fintype.card I : ℝ) * (step σ f x)^2 +
      (∑ i, (f (σ i x) - f x)^2) + (∑ i, (f ((σ i).symm x) - f x)^2) ≤
    4 * (Fintype.card I : ℝ) * (f x)^2 +
      2 * (∑ i, (f (σ i x))^2) + 2 * (∑ i, (f ((σ i).symm x))^2) := by
  let t := step σ f x
  have pt (i : I) :
      4*t*(2*f x + (f (σ i x) + f ((σ i).symm x))) - 8*t^2 +
        (f (σ i x) - f x)^2 + (f ((σ i).symm x) - f x)^2 ≤
      4*(f x)^2 + 2*(f (σ i x))^2 + 2*(f ((σ i).symm x))^2 := by
    linarith only [sq_nonneg (f x + f (σ i x) - 2*t),
      sq_nonneg (f x + f ((σ i).symm x) - 2*t)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pt i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_add_distrib (f := fun _ => 2 * f x),
    Finset.sum_add_distrib (f := fun i => 4*(f x)^2 + 2*(f (σ i x))^2),
    Finset.sum_add_distrib (f := fun _ => 4*(f x)^2),
    ← Finset.mul_sum (f := fun i => (f (σ i x))^2),
    ← Finset.mul_sum (f := fun i => (f ((σ i).symm x))^2)] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have he : (Fintype.card I : ℝ) * (2 * f x) + (∑ i, (f (σ i x) + f ((σ i).symm x))) =
      4 * Fintype.card I * t := by
    have hd : (Fintype.card I : ℝ) ≠ 0 := by positivity
    unfold t step
    rw [mul_add, mul_div_cancel₀ _ (by positivity : (4 * Fintype.card I : ℝ) ≠ 0)]
    ring
  rw [he] at hs
  unfold t at hs
  linarith only [hs]

/-- The loss in one lazy step controls the full forward energy. -/
theorem dissipation (f : X → ℝ) :
    4 * (Fintype.card I : ℝ) * (∑ x, (step σ f x)^2) + energy σ f ≤
      4 * (Fintype.card I : ℝ) * (∑ x, (f x)^2) := by
  have reindex (τ : I → Equiv.Perm X) :
      (∑ x, ∑ i, (f (τ i x))^2) = (Fintype.card I : ℝ) * ∑ x, (f x)^2 := by
    rw [Finset.sum_comm]
    have h (i : I) := Equiv.sum_comp (τ i) (fun x => (f x)^2)
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hr : (∑ x, ∑ i, (f ((σ i).symm x) - f x)^2) = energy σ f := by
    unfold energy
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x i => (f (σ i x) - f x)^2)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp (σ i) (fun x => (f ((σ i).symm x) - f x)^2)]
    exact Finset.sum_congr rfl (fun x _ => by rw [Equiv.symm_apply_apply, sub_sq_comm])
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => local_dissipation σ f x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hr, reindex σ,
    reindex (fun i => (σ i).symm)] at hs
  unfold energy at *
  linarith only [hs]

/-- One-step contraction of the squared norm on the mean-zero subspace. -/
theorem contraction [Nonempty X] (hc : Connected σ) (f : X → ℝ) (hf : ∑ x, f x = 0) :
    (∑ x, (step σ f x)^2) ≤
      Real.exp (-1 / (Fintype.card I * (Fintype.card X : ℝ)^2)) * ∑ x, (f x)^2 := by
  let D := (Fintype.card I : ℝ) * (Fintype.card X : ℝ)^2
  have hD : 0 < D := by unfold D; positivity
  have hd := mul_le_mul_of_nonneg_left (dissipation σ f) (sq_nonneg (Fintype.card X : ℝ))
  have h : D * (∑ x, (step σ f x)^2) ≤ (D-1) * ∑ x, (f x)^2 := by
    unfold D
    linarith only [hd, poincare σ hc f hf]
  have hbound : D-1 ≤ D * Real.exp (-1/D) := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-1/D)) hD.le
    rw [mul_add, mul_div_cancel₀ _ hD.ne'] at he
    linarith only [he]
  apply le_of_mul_le_mul_left _ hD
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right hbound (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private def dev (o : X) (L : ℕ) (x : X) :=
  1 / (Fintype.card X : ℝ) - (walk σ o L x : ℝ)

private theorem dev_zero_sum (o : X) (L : ℕ) : ∑ x, dev σ o L x = 0 := by
  letI : Nonempty X := ⟨o⟩
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp only [dev, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ h, ← Rat.cast_sum, (walk_law σ o L).2,
    Rat.cast_one, sub_self]

private theorem dev_succ (o : X) (L : ℕ) : dev σ o (L+1) = step σ (dev σ o L) := by
  funext x
  let c := 1 / (Fintype.card X : ℝ)
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have he (a b : ℝ) :
      c - (a/2 + b / (4*Fintype.card I)) =
      (c-a)/2 + (Fintype.card I * (c+c) - b) / (4*Fintype.card I) := by
    field_simp
    ring
  unfold dev
  rw [walk, step, step]
  push_cast
  simp only [sub_add_sub_comm (1 / (Fintype.card X : ℝ)) _ (1 / (Fintype.card X : ℝ)),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact he _ _

omit [Nonempty I] in
private theorem dev_initial (o : X) :
    (∑ x, (dev σ o 0 x)^2) = 1 - 1 / (Fintype.card X : ℝ) := by
  letI : Nonempty X := ⟨o⟩
  have hm : (Fintype.card X : ℝ) ≠ 0 := by positivity
  let c := 1 / (Fintype.card X : ℝ)
  have pt (x : X) : (dev σ o 0 x)^2 = c^2 + (if x = o then 1-2*c else 0) := by
    by_cases h : x = o <;> simp [dev, walk, h, c]
    ring
  simp only [pt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold c
  field_simp
  ring

private theorem dev_decay (hc : Connected σ) (o : X) (L : ℕ) :
    (∑ x, (dev σ o L x)^2) ≤
      Real.exp (-(L : ℝ) / (Fintype.card I * (Fintype.card X : ℝ)^2)) := by
  letI : Nonempty X := ⟨o⟩
  induction L with
  | zero =>
    rw [dev_initial]
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero]
    exact sub_le_self _ (by positivity)
  | succ L ih =>
    rw [dev_succ]
    refine (contraction σ hc _ (dev_zero_sum σ o L)).trans ?_
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, Nat.cast_succ]
    congr 1
    ring

/-- Total variation from uniform after `L` lazy steps from a point,
including singleton orbits. -/
theorem mixing (hc : Connected σ) (o : X) (L : ℕ) :
    (((∑ x, |1 / (Fintype.card X : ℚ) - walk σ o L x|) / 2 : ℚ) : ℝ) ≤
      Real.sqrt (Fintype.card X) *
        Real.exp (-(L : ℝ) / (2 * Fintype.card I * (Fintype.card X : ℝ)^2)) / 2 := by
  push_cast
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x => |dev σ o L x|)
  simp only [sq_abs, Finset.card_univ] at hcs
  refine hcs.trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (dev_decay σ hc o L).trans_eq ?_
  congr 1
  ring

/-- The test's prescribed word length works simultaneously on every
orbit with at most `n²` states. -/
theorem mixing_tolerance (hc : Connected σ) (o : X) {n L : ℕ}
    (hm : Fintype.card X ≤ n^2)
    (hL : 2 * (Fintype.card I : ℝ) * (n:ℝ)^4 * Real.log ((n:ℝ) / (1 / (128 * n))) ≤ (L:ℝ)) :
    (∑ x, |1 / (Fintype.card X : ℚ) - walk σ o L x|) / 2 ≤ 1 / (128 * (n:ℚ)) := by
  letI : Nonempty X := ⟨o⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    simp [h, Fintype.card_pos.ne'] at hm
  have hm' : (Fintype.card X : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hm
  let δ := 1 / (128 * (n:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hsqrt : Real.sqrt (Fintype.card X) ≤ (n:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hm'⟩
  have hexp : Real.exp (-(L : ℝ) / (2 * Fintype.card I * (Fintype.card X : ℝ)^2)) ≤
      δ / n := by
    have hden : 2 * Fintype.card I * (Fintype.card X : ℝ)^2 ≤
        2 * Fintype.card I * (n:ℝ)^4 := by
      rw [show (n:ℝ)^4 = ((n:ℝ)^2)^2 by ring]
      gcongr
    have ht : Real.log ((n:ℝ) / δ) ≤ (L:ℝ) / (2 * Fintype.card I * (Fintype.card X : ℝ)^2) :=
      ((le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le hL)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    rw [neg_div]
    refine (Real.exp_le_exp.mpr (neg_le_neg ht)).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  apply (Rat.cast_le (K := ℝ)).mp
  refine (mixing σ hc o L).trans ?_
  push_cast
  calc
    _ ≤ (n : ℝ) * (δ / n) / 2 := by gcongr
    _ = δ / 2 := by rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    _ ≤ δ := by linarith only [hδ]

end
end TongWorld.LazyOrbit
