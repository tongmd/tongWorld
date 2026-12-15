import TongWorld.FiveRoot
import TongWorld.FiveCubic
import TongWorld.FiveLinear
import TongWorld.FiveLift
import TongWorld.FiveQuartic
import TongWorld.FiveLower
import TongWorld.MultiGrowth

/-! # Classification of the middle rank budgets on five labels -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {m : ℕ}

private theorem five_quadratic (hm : 2 ≤ m) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^4 ∧
      MultiFeasible (fun i j : ZMod 5 => i+j) m 2 d (B/(t:ℝ)^2) := by
  refine ⟨(5*m)^2,8/5,by norm_num,fun t ht => ?_⟩
  have hu : 5 ≤ 5*t^2 := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨_,(fiveDen_le hm hu).trans_eq (by ring),?_⟩
  have h := five_lift hm hu
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← div_div] at h
  exact h

private theorem five_split (hm : 2 ≤ m) (ho : ¬fiveObstruction m) :
    ∃ l : ℕ, (m:ℤ) ∣ 5*(5*(l:ℤ)^2 + 5*l + 1) :=
  five_root hm (fun h => ho (.inl h)) (fun p hp hd h => ho (.inr ⟨p,hp,hd,h⟩))

/-- Two-sided estimates and the logarithmic exponent for a fixed budget. -/
def FiveGrowth (m R p q : ℕ) : Prop :=
  let D := fun ε => multiMinimum (fun i j : ZMod 5 => i+j) m R 1 0 ε
  (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    A ≤ (D ε:ℝ)^q * ε^p ∧ (D ε:ℝ)^q * ε^p ≤ B) ∧
  Tendsto (fun ε : ℝ => Real.log (D ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 ((p:ℝ)/q))

private theorem five_growth_of_bounds {R p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hl : ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : ZMod 5 => i+j) m R 1 0 ε:ℝ)^q * ε^p)
    (hu : ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ d : ℕ, d ≤ C*t^p ∧ MultiFeasible (fun i j : ZMod 5 => i+j) m R d (B/(t:ℝ)^q)) :
    FiveGrowth m R p q :=
  ⟨multi_growth_bounds hp hq hl hu,multi_growth_limit hp hq hl hu⟩

/-- A prime congruent to ±2 modulo five or a factor 25 raises both exponents. -/
theorem five_obstructed (hm : 2 ≤ m) (ho : fiveObstruction m) :
    FiveGrowth m 2 4 2 ∧ FiveGrowth m 3 4 3 :=
  ⟨five_growth_of_bounds (by decide) (by decide)
    (five_obstruction_lower hm (by decide) (by decide) ho) (five_quadratic hm),
   five_growth_of_bounds (by decide) (by decide)
    (five_obstruction_lower hm (by decide) (by decide) ho) (five_quartic hm)⟩

/-- In every other case the volume and spacing bounds are attained in order. -/
theorem five_unobstructed (hm : 2 ≤ m) (ho : ¬fiveObstruction m) :
    FiveGrowth m 2 3 2 ∧ FiveGrowth m 3 1 1 := by
  obtain ⟨l,hl⟩ := five_split hm ho
  exact ⟨five_growth_of_bounds (by decide) (by decide) (five_volume_lower hm) (five_cubic hm hl),
    five_growth_of_bounds (by decide) (by decide) (five_spacing_lower hm) (five_linear hm hl)⟩

/-- The exponent pair is (2,4/3) or (3/2,1) according to the modulus alone. -/
theorem five_exponents (hm : 2 ≤ m) :
    let D := fun R ε => multiMinimum (fun i j : ZMod 5 => i+j) m R 1 0 ε
    let limit := fun R (x : ℝ) =>
      Tendsto (fun ε : ℝ => Real.log (D R ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 x)
    (fiveObstruction m ↔ limit 2 2 ∧ limit 3 (4/3)) ∧
    (¬fiveObstruction m ↔ limit 2 (3/2) ∧ limit 3 1) := by
  intro D limit
  have hn : ¬(limit 2 2 ∧ limit 2 (3/2)) := by
    rintro ⟨h,h'⟩
    have := tendsto_nhds_unique h h'
    norm_num at this
  by_cases ho : fiveObstruction m
  · obtain ⟨h₂,h₃⟩ := five_obstructed hm ho
    have he : limit 2 2 := by simpa only [show ((4:ℕ):ℝ) / (2:ℕ) = 2 by norm_num] using h₂.2
    have ht : limit 3 (4/3) := by simpa [limit,D] using h₃.2
    exact ⟨⟨fun _ => ⟨he,ht⟩, fun _ => ho⟩,⟨fun h => (h ho).elim,
      fun h => (hn ⟨he,h.1⟩).elim⟩⟩
  · obtain ⟨h₂,h₃⟩ := five_unobstructed hm ho
    have he : limit 2 (3/2) := by simpa [limit,D] using h₂.2
    have ht : limit 3 1 := by simpa [limit,D] using h₃.2
    exact ⟨⟨fun h => (ho h).elim, fun h => (hn ⟨h.1,he⟩).elim⟩,
      ⟨fun _ => ⟨he,ht⟩,fun _ => ho⟩⟩

end TongWorld.ArithmeticCuts
