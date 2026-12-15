import TongWorld.AxesRank
import TongWorld.SingularGrid

/-! # The denominator obstruction from a three-slice Koszul minor -/

namespace TongWorld.ArithmeticCuts

variable {l t R n : ℕ}

/-- Forming the minor commutes with scalar extension and reduction. -/
theorem axes_cast (K : Type*) [CommRing K]
    (F : AxesModes l t → AxesModes l t → AxesModes l t → ℤ) :
    (Int.castRingHom K).mapMatrix (axesTable F) =
      axesTable (fun i j k => (F i j k : K)) := by
  ext i j
  change (axesTable F i j : K) = _
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [axesTable, axesMinor]

/-- The minor has twice as many rows as the side length, and the
numerator costs at most twice the CP rank. The resulting volume test is a square. -/
theorem axes_singular {d : ℕ} {δ : ℝ} (hn : 0 < n) (hl : l+t = n)
    (hd : 0 < d) (hδ : 0 < δ)
    (A H F : AxesModes l t → AxesModes l t → AxesModes l t → ℤ)
    (a b c : Fin R → AxesModes l t → ℝ)
    (ha : ∀ i j k, (A i j k : ℝ) = ∑ r, a r i * b r j * c r k)
    (hf : ∀ i j k, F i j k = (d:ℤ)*H i j k - A i j k)
    (he : ∀ i j k, |(F i j k : ℝ)| ≤ (d:ℝ)*δ)
    (hlt : (d:ℝ)^R * ((2*(n:ℝ))*δ)^n < 1) :
    (axesTable F).det = 0 := by
  have hsize : Fintype.card (AxesIndex l t) = 2*n := by
    simp [AxesIndex]
    omega
  have hn' : 0 < Fintype.card (AxesIndex l t) := by omega
  apply singular_grid_sqrt (R := 2*R) hn' hd hδ.le (axesTable F) (axesTable H) (axesTable A)
  · ext i j
    change axesTable F i j = (d:ℤ) * axesTable H i j - axesTable A i j
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [axesTable, axesMinor, hf] <;> ring
  · rw [axes_cast]
    exact axes_rank a b c _ ha
  · intro i j
    have hz : 0 ≤ (d:ℝ)*δ := by positivity
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [axesTable, axesMinor, he, hz]
  · have hs : Real.sqrt (Fintype.card (AxesIndex l t)) ≤ (Fintype.card (AxesIndex l t):ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      exact le_self_pow₀ (by exact_mod_cast hn') (by decide)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hs hδ.le) _) (by positivity)) ?_
    rw [hsize, Nat.cast_mul, Nat.cast_ofNat, mul_comm 2 n, mul_comm 2 R,
      pow_mul, pow_mul, ← mul_pow]
    exact pow_lt_one₀ (by positivity) hlt (by decide)

end TongWorld.ArithmeticCuts
