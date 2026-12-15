import TongWorld.RobustMerge

/-!
# Denominator cost of a single product

A Latin tensor has a permutation matrix in every slice. On a slice with
small error, an outer product has interface dimension one. Solving the
resulting rank inequality for the common output denominator gives a
lower bound on its logarithm.
-/

namespace TongWorld.ArithmeticCuts
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I] {P : I → I → I → Prop}
    {m d : ℕ} {ε : ℝ}

/-- The common denominator is imposed on the product of the three values.
The divisible correction has no magnitude constraint. -/
theorem rank_one_precision_lower (hp : Latin P) (hm : 1 < m) (hd : 0 < d)
    (a b c : I → ℝ) (A G : I → I → I → ℤ) (E : I → I → I → ℝ)
    (ha : ∀ i j k, a i * b j * c k = (A i j k : ℝ) / d)
    (h : ∀ i j k, a i * b j * c k + (m : ℝ) * G i j k + E i j k =
      if P i j k then 1 else 0)
    (hε : 0 ≤ ε) (hu : ε < 1)
    (hE : ∑ i, ∑ j, ∑ k, (E i j k)^2 ≤ ε^2 * (Fintype.card I : ℝ)^2) :
    ((1 - ε^2) * Fintype.card I - 1) * Real.log m -
      (1 - ε^2) * Fintype.card I * Real.log (1 + ε / Real.sqrt (1 - ε^2)) ≤
      Real.log d := by
  have hr := robust_latin_interface (X := Unit) (Y := Unit) (Z := Unit)
    (a := fun i _ _ => a i) (b := fun j _ _ => b j) (c := fun k _ _ => c k)
    hp hm hd A G E (by simpa only [triangle, Fintype.sum_unique] using ha)
    (by simpa only [triangle, Fintype.sum_unique] using h) hε hu hE
  have hm' : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hd' : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hden := add_pos_of_pos_of_nonneg hm' hd'
  have hone : retainedDimension (Fintype.card I) m d ε ≤ 1 := by simpa using hr
  rw [retainedDimension, div_le_iff₀ hden, one_mul] at hone
  linarith only [hone]

/-- One third relative Frobenius error still forces the logarithm of the
denominator to grow at least as (2N/3 - 1) log m, for m ≥ 16. -/
theorem rank_one_precision_third (hp : Latin P) (hm : 16 ≤ m) (hd : 0 < d)
    (a b c : I → ℝ) (A G : I → I → I → ℤ) (E : I → I → I → ℝ)
    (ha : ∀ i j k, a i * b j * c k = (A i j k : ℝ) / d)
    (h : ∀ i j k, a i * b j * c k + (m : ℝ) * G i j k + E i j k =
      if P i j k then 1 else 0)
    (hε : 0 ≤ ε) (hu : ε ≤ 1/3)
    (hE : ∑ i, ∑ j, ∑ k, (E i j k)^2 ≤ ε^2 * (Fintype.card I : ℝ)^2) :
    ((2 : ℝ)/3 * Fintype.card I - 1) * Real.log m ≤ Real.log d := by
  have hm1 : 1 < m := by omega
  have hr := rank_one_precision_lower hp hm1 hd a b c A G E ha h hε (by linarith) hE
  have hm' : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm1)
  have hm4 : 4 * Real.log 2 ≤ Real.log m := by
    have hpow : (2 : ℝ)^4 ≤ m := by exact_mod_cast (show 2^4 ≤ m from hm)
    simpa [Real.log_pow] using Real.log_le_log (by norm_num) hpow
  have hs : (8 : ℝ)/9 ≤ 1 - ε^2 := by nlinarith
  have ht : ε ≤ Real.sqrt (1 - ε^2) :=
    (Real.le_sqrt hε (by linarith)).mpr (by linarith)
  have hpos := Real.sqrt_pos.mpr (by linarith : 0 < 1 - ε^2)
  have hl : Real.log (1 + ε / Real.sqrt (1 - ε^2)) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) (by linarith [div_le_one_of_le₀ ht hpos.le])
  have hdiff : (3 : ℝ)/4 * Real.log m ≤
      Real.log m - Real.log (1 + ε / Real.sqrt (1 - ε^2)) := by linarith
  have hcoef := mul_le_mul hs hdiff (by positivity) (by linarith)
  have hscaled := mul_le_mul_of_nonneg_left hcoef
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  linarith only [hr, hscaled]

end
end TongWorld.ArithmeticCuts
