import TongWorld.LocalLatticeClock
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Volume and metric limit of lattice balls

Only the top binomial coefficient contributes to the leading volume.
After division by the radius, rounding each real coordinate toward zero
produces a point of the grid without increasing its ℓ¹ norm. The same
construction applies to every center of a quotient with no short relation.
-/

namespace TongWorld.LocalLatticeClock

open Filter Asymptotics
open scoped Topology Classical
noncomputable section

variable {d r : ℕ}

private theorem choose_scaled (j : ℕ) :
    Tendsto (fun r : ℕ => (r.choose j : ℝ) / (r:ℝ)^j) atTop (𝓝 (1 / (j.factorial:ℝ))) := by
  have he : (fun r : ℕ => (r:ℝ)^j) ~[atTop] (fun r : ℕ => (r:ℝ)^j) := IsEquivalent.refl
  apply ((isEquivalent_choose j).div he).tendsto_nhds_iff.mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
  have hp : (r:ℝ)^j ≠ 0 := by positivity
  rw [div_right_comm, div_self hp]

private theorem lower_terms (d : ℕ) :
    Tendsto (fun r : ℕ => ∑ j ∈ Finset.range d,
      (2:ℝ)^j * d.choose j * r.choose j / (r:ℝ)^d) atTop (𝓝 0) := by
  have term (j : ℕ) (hj : j ∈ Finset.range d) :
      Tendsto (fun r : ℕ => (2:ℝ)^j * d.choose j * r.choose j / (r:ℝ)^d) atTop (𝓝 0) := by
    have hj' := Finset.mem_range.mp hj
    have hz := ((choose_scaled j).mul
      (tendsto_one_div_atTop_nhds_zero_nat.pow (d-j))).const_mul ((2:ℝ)^j * d.choose j)
    rw [zero_pow (by omega : d-j ≠ 0), mul_zero, mul_zero] at hz
    apply hz.congr'
    exact Eventually.of_forall fun r => by
      dsimp only
      rw [div_pow, one_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hj'.le, mul_one,
        ← mul_div_assoc]
  simpa only [Finset.sum_const_zero] using tendsto_finset_sum (Finset.range d) term

/-- The normalized volume polynomial converges to the volume of the real
ℓ¹ unit ball in every fixed dimension. -/
theorem ball_growth_limit (d : ℕ) :
    Tendsto (fun r : ℕ =>
      ((∑ j ∈ Finset.range (min d r + 1), 2^j * d.choose j * r.choose j : ℕ) : ℝ) /
        (r:ℝ)^d) atTop (𝓝 ((2:ℝ)^d / d.factorial)) := by
  have h := (lower_terms d).add ((choose_scaled d).const_mul ((2:ℝ)^d))
  rw [zero_add, ← mul_div_assoc, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop d] with r hr
  simp only [min_eq_left hr, Finset.sum_range_succ, Nat.choose_self, mul_one,
    Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    add_div, Finset.sum_div, mul_div_assoc]

/-- Apply the count to the identity quotient to recover the grid itself. -/
theorem gridBall_growth_limit (d : ℕ) :
    Tendsto (fun r : ℕ => (Nat.card (GridBall d r) : ℝ) / (r:ℝ)^d)
      atTop (𝓝 ((2:ℝ)^d / d.factorial)) := by
  apply (ball_growth_limit d).congr'
  refine Eventually.of_forall fun r => ?_
  let φ := AddMonoidHom.id (Lattice d)
  have hs : Function.Surjective φ := fun x => ⟨x,rfl⟩
  have h : NoShort φ r := fun _ _ hm => hm
  dsimp only
  rw [Nat.card_congr (localChart φ hs h 0), ambient_ball_card φ hs h]

/-- Coordinates in units of the ball radius. -/
def scaledGrid (m : GridBall d r) (i : Fin d) : ℝ := (m.val i : ℝ) / r

private theorem length_cast (m : Lattice d) : (length₁ m : ℝ) = ∑ i, |(m i : ℝ)| := by
  simp only [length₁, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

theorem scaledGrid_mem (hr : 0 < r) (m : GridBall d r) :
    ∑ i, |scaledGrid m i| ≤ 1 := by
  have hp : 0 < (r:ℝ) := by positivity
  simp only [scaledGrid, abs_div, abs_of_pos hp, ← Finset.sum_div, ← length_cast]
  rw [div_le_iff₀ hp, one_mul]
  exact_mod_cast m.property

theorem scaledGrid_distance (u v : GridBall d r) :
    (∑ i, |scaledGrid u i - scaledGrid v i|) = (length₁ (u.val-v.val) : ℝ) / r := by
  simp only [scaledGrid, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r),
    ← Finset.sum_div, length_cast, Pi.sub_apply, Int.cast_sub]

theorem scaledGrid_injective (hr : 0 < r) :
    Function.Injective (scaledGrid (d := d) (r := r)) := by
  intro u v h
  apply Subtype.ext
  funext i
  have he := congrFun h i
  unfold scaledGrid at he
  have hp : (r:ℝ) ≠ 0 := by positivity
  exact Int.cast_injective (div_left_inj' hp |>.mp he)

private def towardZero (x : ℝ) : ℤ := if 0 ≤ x then ⌊x⌋ else -⌊-x⌋

private theorem towardZero_bounds (x : ℝ) :
    |(towardZero x : ℝ)| ≤ |x| ∧ |x - (towardZero x : ℝ)| ≤ 1 := by
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (⌊t⌋ : ℝ) ∧ (⌊t⌋ : ℝ) ≤ t ∧ t - (⌊t⌋ : ℝ) ≤ 1 :=
    ⟨by exact_mod_cast Int.floor_nonneg.mpr ht, Int.floor_le t, by linarith [Int.lt_floor_add_one t]⟩
  unfold towardZero
  split
  · next hx =>
    obtain ⟨ha,hb,hc⟩ := pos x hx
    rw [abs_of_nonneg ha, abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr hb)]
    exact ⟨hb,hc⟩
  · next hx =>
    obtain ⟨ha,hb,hc⟩ := pos (-x) (by linarith)
    rw [Int.cast_neg, abs_neg, abs_of_nonneg ha, abs_of_neg (lt_of_not_ge hx),
      abs_of_nonpos (by linarith : x - -(⌊-x⌋:ℝ) ≤ 0)]
    exact ⟨hb,by linarith⟩

/-- Coordinatewise rounding toward zero stays in the closed ball and
costs at most one grid spacing in each coordinate. -/
theorem scaledGrid_net (hr : 0 < r) (x : Fin d → ℝ) (hx : ∑ i, |x i| ≤ 1) :
    ∃ m : GridBall d r, (∑ i, |x i - scaledGrid m i|) ≤ (d:ℝ) / r := by
  let m : Lattice d := fun i => towardZero (x i * r)
  have hp : 0 < (r:ℝ) := by positivity
  have hl : length₁ m ≤ r := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [length_cast]
    calc
      _ ≤ ∑ i, |x i * r| :=
        Finset.sum_le_sum fun i _ => (towardZero_bounds (x i * r)).1
      _ = (∑ i, |x i|) * r := by simp only [abs_mul, abs_of_pos hp, Finset.sum_mul]
      _ ≤ (r:ℝ) := by simpa using mul_le_mul_of_nonneg_right hx hp.le
  refine ⟨⟨m,hl⟩,?_⟩
  have pt (i : Fin d) : |x i - (m i:ℝ) / r| ≤ 1 / (r:ℝ) := by
    rw [show x i - (m i:ℝ) / r = (x i * r - (m i:ℝ)) / r by
      rw [sub_div, mul_div_cancel_right₀ _ hp.ne'], abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (towardZero_bounds (x i * r)).2 hp.le
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => pt i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- For every center the ambient ball embeds into the real ℓ¹ unit ball.
The embedding preserves the ambient distances divided by the radius,
and its image is a d/r net. -/
theorem ambient_ball_net {A : Type*} [AddCommGroup A] (φ : Lattice d →+ A)
    (hs : Function.Surjective φ) (h : NoShort φ r) (hr : 0 < r) (x : A) :
    ∃ F : {y : A // wordDist φ hs x y ≤ r} ↪ (Fin d → ℝ),
      (∀ y, ∑ i, |F y i| ≤ 1) ∧
      (∀ y z, (∑ i, |F y i - F z i|) = (wordDist φ hs y.val z.val : ℝ) / r) ∧
      ∀ t : Fin d → ℝ, (∑ i, |t i|) ≤ 1 → ∃ y, (∑ i, |t i - F y i|) ≤ (d:ℝ) / r := by
  let e := localChart φ hs h x
  let F : {y : A // wordDist φ hs x y ≤ r} ↪ (Fin d → ℝ) :=
    ⟨scaledGrid ∘ e.symm, (scaledGrid_injective hr).comp e.symm.injective⟩
  refine ⟨F,fun y => scaledGrid_mem hr (e.symm y),?_,?_⟩
  · intro y z
    obtain ⟨u,rfl⟩ := e.surjective y
    obtain ⟨v,rfl⟩ := e.surjective z
    have hd := ambient_distance φ hs h x u.val v.val u.property v.property
    change (∑ i, |scaledGrid (e.symm (e u)) i - scaledGrid (e.symm (e v)) i|) =
      (wordDist φ hs (x + φ u.val) (x + φ v.val) : ℝ) / r
    rw [e.symm_apply_apply, e.symm_apply_apply, hd, ← scaledGrid_distance v u]
    exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  · intro t ht
    obtain ⟨m,hm⟩ := scaledGrid_net hr t ht
    refine ⟨e m,?_⟩
    change (∑ i, |t i - scaledGrid (e.symm (e m)) i|) ≤ _
    rwa [e.symm_apply_apply]

/-- Along any sequence of short-relation-free charts of growing radii,
the same volume limit holds for arbitrary choices of centers. -/
theorem ambient_ball_growth_limit {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    (φ : ∀ n, Lattice d →+ A n) (hs : ∀ n, Function.Surjective (φ n))
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) (h : ∀ᶠ n in atTop, NoShort (φ n) (r n))
    (x : ∀ n, A n) :
    Tendsto (fun n => (Nat.card {y : A n // wordDist (φ n) (hs n) (x n) y ≤ r n} : ℝ) /
      (r n : ℝ)^d) atTop (𝓝 ((2:ℝ)^d / d.factorial)) := by
  apply ((ball_growth_limit d).comp hr).congr'
  filter_upwards [h] with n hn
  simp only [Function.comp_apply, ambient_ball_card (φ n) (hs n) hn (x n)]

end
end TongWorld.LocalLatticeClock
