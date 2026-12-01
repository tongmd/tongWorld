import TongWorld.FiniteGeometry

/-! # The nonuniform near-null limit of actual discrete diamond counts -/
namespace TongWorld
open Filter
open scoped Topology

/-- Null intervals retain their full one-dimensional boundary count. -/
theorem null_lattice_diamond_card (n : ℕ) :
    (latticeCausalDiamond n (n : ℤ)).card = n+1 := by
  have h := lattice_causal_diamond_card n (n : ℤ) (by omega) le_rfl
  norm_num at h
  exact_mod_cast h

/-- At fixed lattice distance k≥1 from a null ray, the relative correction
converges to 1/k, not zero. We parameterize N=n+k and J=n so every member is
causal; this is exactly the eventual family J=N−k. -/
theorem near_null_relative_correction (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ =>
      let A : ℝ := (((n+k : ℕ) : ℝ)^2 - (n : ℝ)^2)/2
      ((latticeCausalDiamond (n+k) (n : ℤ)).card - A) / A)
      atTop (𝓝 (1/(k : ℝ))) := by
  let A : ℕ → ℝ := fun n => (((n+k : ℕ) : ℝ)^2 - (n : ℝ)^2)/2
  let e : ℕ → ℝ := fun n => (latticeCausalDiamond (n+k) (n : ℤ)).card - A n
  have hd (n : ℕ) : 0 < (n : ℝ)+1 := by positivity
  have hseq : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlo : Tendsto (fun n : ℕ => 1 + ((k : ℝ)-1/2)*((n : ℝ)+1)⁻¹)
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.add (hseq.const_mul ((k : ℝ)-1/2))
  have hhi : Tendsto (fun n : ℕ => 1 + (k : ℝ)*((n : ℝ)+1)⁻¹)
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.add (hseq.const_mul (k : ℝ))
  have he : Tendsto (fun n : ℕ => e n / ((n : ℝ)+1)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    · intro n
      change 1 + ((k : ℝ)-1/2)*((n : ℝ)+1)⁻¹ ≤ e n/((n : ℝ)+1)
      have h := (lattice_diamond_area_error (n+k) (n : ℤ) (by omega) (by omega)).1
      change ((n+k : ℕ) : ℝ)+1/2 ≤ e n at h
      have ha : (1 + ((k : ℝ)-1/2)*((n : ℝ)+1)⁻¹) =
          ((n : ℝ)+(k : ℝ)+1/2)/((n : ℝ)+1) := by field_simp; ring
      rw [ha]
      apply div_le_div_of_nonneg_right _ (hd n).le
      simpa only [Nat.cast_add] using h
    · intro n
      change e n/((n : ℝ)+1) ≤ 1+(k : ℝ)*((n : ℝ)+1)⁻¹
      have h := (lattice_diamond_area_error (n+k) (n : ℤ) (by omega) (by omega)).2
      change e n ≤ ((n+k : ℕ) : ℝ)+1 at h
      have ha : (1 + (k : ℝ)*((n : ℝ)+1)⁻¹) =
          ((n : ℝ)+(k : ℝ)+1)/((n : ℝ)+1) := by field_simp; ring
      rw [ha]
      apply div_le_div_of_nonneg_right _ (hd n).le
      simpa only [Nat.cast_add] using h
  have hA : Tendsto (fun n : ℕ => A n / ((n : ℝ)+1)) atTop (𝓝 (k : ℝ)) := by
    have h := (tendsto_const_nhds (x := (k : ℝ))).add (hseq.const_mul ((k : ℝ)^2/2-k))
    convert h using 1
    · funext n
      dsimp [A]
      push_cast
      field_simp
      ring
    · ring
  have h := he.div hA (by exact_mod_cast hk.ne')
  convert h using 1
  funext n
  dsimp [e,A]
  field_simp

end TongWorld
