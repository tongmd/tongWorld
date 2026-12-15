import TongWorld.KoszulRank
import TongWorld.SingularGrid

/-! # The denominator obstruction from a three-slice Koszul minor -/

namespace TongWorld.ArithmeticCuts

variable {l : ℕ}

/-- Forming the minor commutes with scalar extension and reduction. -/
theorem koszul_cast (K : Type*) [CommRing K]
    (F : Fin (l+2) → Fin (l+2) → Fin (l+2) → ℤ) :
    (Int.castRingHom K).mapMatrix (koszulTable F) =
      koszulTable (fun i j k => (F i j k : K)) := by
  ext i j
  change (koszulTable F i j : K) = _
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [koszulTable, koszulMinor, koszulSlice]

/-- The minor has twice as many rows as the side length, while two
products cost only four ranks. The resulting volume test is a square. -/
theorem koszul_singular {d : ℕ} {δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (A H F : Fin (l+2) → Fin (l+2) → Fin (l+2) → ℤ)
    (a b c : Fin 2 → Fin (l+2) → ℝ)
    (ha : ∀ i j k, (A i j k : ℝ) = ∑ r, a r i * b r j * c r k)
    (hf : ∀ i j k, F i j k = (d:ℤ)*H i j k - A i j k)
    (he : ∀ i j k, |(F i j k : ℝ)| ≤ (d:ℝ)*δ)
    (hlt : (d:ℝ)^2 * ((2*↑(l+2 : ℕ) : ℝ)*δ)^(l+2) < 1) :
    (koszulTable F).det = 0 := by
  have hsize : Fintype.card (KoszulIndex l) = 2*(l+2) := by
    simp [KoszulIndex]
    omega
  have hn : 0 < Fintype.card (KoszulIndex l) := by omega
  apply singular_grid_sqrt (R := 4) hn hd hδ.le (koszulTable F) (koszulTable H) (koszulTable A)
  · ext i j
    change koszulTable F i j = (d:ℤ) * koszulTable H i j - koszulTable A i j
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [koszulTable, koszulMinor, koszulSlice, hf] <;> ring
  · rw [koszul_cast]
    exact koszul_rank a b c _ ha
  · intro i j
    have hz : 0 ≤ (d:ℝ)*δ := by positivity
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [koszulTable, koszulMinor, koszulSlice, he, hz]
  · have hs : Real.sqrt (Fintype.card (KoszulIndex l)) ≤ (Fintype.card (KoszulIndex l):ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      exact le_self_pow₀ (by exact_mod_cast hn) (by decide)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hs hδ.le) _) (by positivity)) ?_
    rw [hsize, Nat.cast_mul, Nat.cast_ofNat, mul_comm 2 (l+2), pow_mul,
      show (d:ℝ)^4 = ((d:ℝ)^2)^2 by ring, ← mul_pow]
    exact pow_lt_one₀ (by positivity) hlt (by decide)

end TongWorld.ArithmeticCuts
