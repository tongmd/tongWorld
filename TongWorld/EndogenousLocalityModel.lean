import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace TongWorld

/-- Normalized Laplacian eigenvalue of the `n`-vertex cyclic ring `C_n` at Fourier mode `k`:
    `λ_ring(n, k) = 1 - cos(2πk / n) = 2 sin²(πk / n)`. -/
noncomputable def ringLaplacianEigenvalue (n k : ℕ) : ℝ :=
  1 - Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))

/-- Hybrid kernel eigenvalue interpolating between `S_n`-exchangeable complete-graph collapse
    (`ε = 0`, eigenvalue `n/(n-1)`) and cyclic `ℤ_n` nearest-neighbor locality (`ε = 1`). -/
noncomputable def hybridLaplacianEigenvalue (n k : ℕ) (ε : ℝ) : ℝ :=
  (1 - ε) * ((n : ℝ) / ((n : ℝ) - 1)) + ε * ringLaplacianEigenvalue n k

/-- Exact half-angle identity `1 - cos(2πk/n) = 2 sin²(πk/n)`. -/
theorem ringLaplacianEigenvalue_eq_two_sin_sq (n k : ℕ) :
    ringLaplacianEigenvalue n k = 2 * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 := by
  unfold ringLaplacianEigenvalue
  have harg : 2 * Real.pi * (k : ℝ) / (n : ℝ) = 2 * (Real.pi * (k : ℝ) / (n : ℝ)) := by ring
  rw [harg, Real.cos_two_mul']
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / (n : ℝ))
  linarith

/-- Nonnegativity of every cyclic ring Laplacian eigenvalue. -/
theorem ringLaplacianEigenvalue_nonneg (n k : ℕ) :
    0 ≤ ringLaplacianEigenvalue n k := by
  rw [ringLaplacianEigenvalue_eq_two_sin_sq]
  positivity

/-- Upper bound `λ_ring(n, k) ≤ 2` for all `n, k`. -/
theorem ringLaplacianEigenvalue_le_two (n k : ℕ) :
    ringLaplacianEigenvalue n k ≤ 2 := by
  unfold ringLaplacianEigenvalue
  have h := Real.neg_one_le_cos (2 * Real.pi * (k : ℝ) / (n : ℝ))
  linarith

/-- Zero mode vanishes identically: `λ_ring(n, 0) = 0`. -/
theorem ringLaplacianEigenvalue_zero (n : ℕ) :
    ringLaplacianEigenvalue n 0 = 0 := by
  unfold ringLaplacianEigenvalue
  simp

/-- Exact endpoint recovery at `ε = 0`: full `S_n` spectral collapse `n / (n - 1)`. -/
theorem hybridLaplacianEigenvalue_at_zero (n k : ℕ) :
    hybridLaplacianEigenvalue n k 0 = (n : ℝ) / ((n : ℝ) - 1) := by
  unfold hybridLaplacianEigenvalue
  ring

/-- Exact endpoint recovery at `ε = 1`: pure `ℤ_n` ring dispersion. -/
theorem hybridLaplacianEigenvalue_at_one (n k : ℕ) :
    hybridLaplacianEigenvalue n k 1 = ringLaplacianEigenvalue n k := by
  unfold hybridLaplacianEigenvalue
  ring

/-- Escaping `S_n`-exchangeability collapse: for any `n ≥ 4`, the fundamental ring mode
    `λ_ring(n, 1)` is strictly smaller than the second harmonic `λ_ring(n, 2)`. -/
theorem ring_escapes_spectral_collapse {n : ℕ} (hn : 4 ≤ n) :
    ringLaplacianEigenvalue n 1 < ringLaplacianEigenvalue n 2 := by
  unfold ringLaplacianEigenvalue
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1_nonneg : 0 ≤ 2 * Real.pi * (1 : ℝ) / (n : ℝ) := by positivity
  have h1_lt_h2 : 2 * Real.pi * (1 : ℝ) / (n : ℝ) < 2 * Real.pi * (2 : ℝ) / (n : ℝ) := by
    apply div_lt_div_of_pos_right _ hn_pos
    linarith
  have h2_le_pi : 2 * Real.pi * (2 : ℝ) / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hn_pos]
    nlinarith
  have hcos : Real.cos (2 * Real.pi * (2 : ℝ) / (n : ℝ)) <
      Real.cos (2 * Real.pi * (1 : ℝ) / (n : ℝ)) :=
    Real.strictAntiOn_cos ⟨h1_nonneg, le_trans (le_of_lt h1_lt_h2) h2_le_pi⟩
      ⟨le_trans h1_nonneg (le_of_lt h1_lt_h2), h2_le_pi⟩ h1_lt_h2
  simp only [Nat.cast_one, Nat.cast_ofNat]
  linarith

/-- Any positive local weight `ε > 0` immediately breaks `S_n` spectral degeneracy for `n ≥ 4`. -/
theorem hybrid_escapes_spectral_collapse {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    hybridLaplacianEigenvalue n 1 ε < hybridLaplacianEigenvalue n 2 ε := by
  unfold hybridLaplacianEigenvalue
  have hring := ring_escapes_spectral_collapse hn
  nlinarith

/-- Diffusive continuum dispersion upper bound: for all `n ≥ 1` and `k : ℕ`,
    `n² · λ_ring(n, k) ≤ 2 π² k²`. -/
theorem ring_diffusive_dispersion_upper (n k : ℕ) (hn : 0 < n) :
    ((n : ℝ) ^ 2) * ringLaplacianEigenvalue n k ≤ 2 * (Real.pi ^ 2) * ((k : ℝ) ^ 2) := by
  rw [ringLaplacianEigenvalue_eq_two_sin_sq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have harg_nonneg : 0 ≤ Real.pi * (k : ℝ) / (n : ℝ) := by positivity
  have hsin_le : Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ≤ Real.pi * (k : ℝ) / (n : ℝ) :=
    Real.sin_le harg_nonneg
  have hsin_abs : |Real.sin (Real.pi * (k : ℝ) / (n : ℝ))| ≤ Real.pi * (k : ℝ) / (n : ℝ) := by
    rw [abs_le]
    constructor
    · have := Real.neg_one_le_sin (Real.pi * (k : ℝ) / (n : ℝ))
      have h2 := Real.sin_le (by linarith : 0 ≤ Real.pi * (k : ℝ) / (n : ℝ))
      -- Actually `|sin x| ≤ |x| = x` for `x ≥ 0`
      have hneg := Real.abs_sin_le_abs (x := Real.pi * (k : ℝ) / (n : ℝ))
      rw [abs_of_nonneg harg_nonneg] at hneg
      exact (abs_le.mp hneg).1
    · exact hsin_le
  have hsq : (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 ≤ (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 := by
    nlinarith [sq_abs (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))), abs_nonneg (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))]
  have hmul : ((n : ℝ) ^ 2) * (2 * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2) ≤
      ((n : ℝ) ^ 2) * (2 * (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2) := by
    nlinarith [sq_nonneg (n : ℝ)]
  have hsimp : ((n : ℝ) ^ 2) * (2 * (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2) =
      2 * (Real.pi ^ 2) * ((k : ℝ) ^ 2) := by
    field_simp [ne_of_gt hn_pos]
    ring
  linarith

end TongWorld
