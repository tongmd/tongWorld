import TongWorld.ArithmeticMerge
import TongWorld.ArithmeticRobustRank

/-!
# Endpoint records under a physical norm error

The common denominator applies to the output of the network, not to each
local factor. Each Latin slice permutes the columns of an identity matrix.
The slices partition the entire perturbation. One of them therefore meets
the relative error budget of the full graph tensor.
-/
namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {a : I → X → Y → ℝ} {b : I → Y → Z → ℝ} {c : I → Z → X → ℝ}
    {m d : ℕ} {ε : ℝ}

/-- Every input pair contributes a single unit entry to the graph tensor. -/
theorem decoder_energy {J : Type*} [Fintype J] [DecidableEq J] (D : J → J → J) :
    (∑ i, ∑ j, ∑ k, (if D i j = k then (1 : ℝ) else 0)^2) = (Fintype.card J : ℝ)^2 := by
  simp [ite_pow, sq]

/-- Lower bound measured in interface dimension. -/
def retainedDimension (N m d : ℕ) (ε : ℝ) : ℝ :=
  (1 - ε^2) * N * (Real.log m - Real.log (1 + ε / Real.sqrt (1 - ε^2))) /
    (Real.log m + Real.log d)

theorem robust_latin_interface {P : I → I → I → Prop} (hp : Latin P)
    (hm : 1 < m) (hd : 0 < d) (A G : I → I → I → ℤ) (E : I → I → I → ℝ)
    (ha : ∀ i j k, triangle a b c i j k = (A i j k : ℝ) / d)
    (h : ∀ i j k, triangle a b c i j k + (m : ℝ) * G i j k + E i j k =
      if P i j k then 1 else 0)
    (hε : 0 ≤ ε) (hu : ε < 1)
    (hE : ∑ i, ∑ j, ∑ k, (E i j k)^2 ≤ ε^2 * (Fintype.card I : ℝ)^2) :
    retainedDimension (Fintype.card I) m d ε ≤ (Fintype.card X : ℝ) * Fintype.card Y := by
  obtain ⟨j, hj⟩ : ∃ j, ∑ i, ∑ k, (E i j k)^2 ≤ ε^2 * Fintype.card I := by
    by_contra! hn
    have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hn j
    rw [Finset.sum_comm (f := fun i j => ∑ k, (E i j k)^2)] at hE
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
    linarith
  obtain ⟨σ,hσ⟩ := hp.slice j
  let U : Matrix I I ℤ := Matrix.of fun i k => A i j (σ k)
  let V : Matrix I I ℤ := Matrix.of fun i k => G i j (σ k)
  let W : Matrix I I ℝ := Matrix.of fun i k => E i j (σ k)
  have hw : ∑ i, ∑ k, (W i k)^2 ≤ ε^2 * Fintype.card I := by
    exact (Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun k => (E i j k)^2)).le.trans hj
  have hi := robust_identity_rank hm hd U V W (fun i k => by
    simpa [U,V,W,Matrix.one_apply,hσ,ha] using h i j (σ k)) hε hu hw
  let L : Matrix I (X × Y) ℝ := Matrix.of fun i p => a i p.1 p.2
  let R : Matrix (X × Y) I ℝ := Matrix.of fun p k => ∑ z, b j p.2 z * c (σ k) z p.1
  have hmul : (Int.castRingHom ℝ).mapMatrix U = (d : ℝ) • (L * R) := by
    ext i k
    have ht : (L * R) i k = triangle a b c i j (σ k) := by
      simp [Matrix.mul_apply, L, R, Fintype.sum_prod_type, triangle, Finset.mul_sum, mul_assoc]
    rw [Matrix.smul_apply, smul_eq_mul, ht, ha, mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)]
    rfl
  rw [hmul, ← Matrix.smul_mul] at hi
  refine hi.trans ?_
  rw [← Nat.cast_mul, ← Fintype.card_prod]
  exact_mod_cast (Matrix.rank_mul_le_left ((d : ℝ) • L) R).trans (Matrix.rank_le_card_width _)

omit [DecidableEq I] [Nonempty I] in
private theorem rotate_norm (E : I → I → I → ℝ) :
    (∑ j, ∑ k, ∑ i, (E i j k)^2) = ∑ i, ∑ j, ∑ k, (E i j k)^2 := by
  rw [Finset.sum_comm (f := fun i j => ∑ k, (E i j k)^2)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- All three cut dimensions of a real network computing a record merger.
The true squared Frobenius norm of the target is N² for N records. -/
theorem robust_merge_dimensions {H : Type*} [Group H] [MulAction H I] (o : I)
    (reach : Function.Surjective (fun g : H => g • o))
    {D : I → I → I} (hD : RecordMerge.Exact H o D)
    (hm : 1 < m) (hd : 0 < d) (A G : I → I → I → ℤ) (E : I → I → I → ℝ)
    (ha : ∀ i j k, triangle a b c i j k = (A i j k : ℝ) / d)
    (h : ∀ i j k, triangle a b c i j k + (m : ℝ) * G i j k + E i j k =
      if D i j = k then 1 else 0)
    (hε : 0 ≤ ε) (hu : ε < 1)
    (hE : ∑ i, ∑ j, ∑ k, (E i j k)^2 ≤ ε^2 * (Fintype.card I : ℝ)^2) :
    retainedDimension (Fintype.card I) m d ε ≤ (Fintype.card X : ℝ) * Fintype.card Y ∧
    retainedDimension (Fintype.card I) m d ε ≤ (Fintype.card Y : ℝ) * Fintype.card Z ∧
    retainedDimension (Fintype.card I) m d ε ≤ (Fintype.card Z : ℝ) * Fintype.card X := by
  have hp := exact_latin o reach hD
  refine ⟨robust_latin_interface hp hm hd A G E ha ?_ hε hu hE,
    robust_latin_interface (a := b) (b := c) (c := a) hp.rotate_once hm hd
      (fun j k i => A i j k) (fun j k i => G i j k) (fun j k i => E i j k)
      (fun j k i => (rotate a b c i j k).trans (ha i j k)) ?_ hε hu
      ((rotate_norm E).le.trans hE),
    robust_latin_interface (a := c) (b := a) (c := b) hp.rotate_once.rotate_once hm hd
      (fun k i j => A i j k) (fun k i j => G i j k) (fun k i j => E i j k)
      (fun k i j => (rotate c a b k i j).symm.trans (ha i j k)) ?_ hε hu
      ((rotate_norm (fun j k i => E i j k)).le.trans ((rotate_norm E).le.trans hE))⟩
  · intro i j k
    rw [h i j k]
    by_cases hh : D i j = k <;> simp [hh]
  · intro j k i
    rw [rotate a b c, h i j k]
    by_cases hh : D i j = k <;> simp [hh]
  · intro k i j
    rw [← rotate c a b, h i j k]
    by_cases hh : D i j = k <;> simp [hh]


theorem retain_over_half (N : ℕ) (hN : 0 < N)
    (hm : 16 ≤ m) (hd : 0 < d) (hmd : d^4 ≤ m)
    (hε : 0 ≤ ε) (hu : ε ≤ 1/3) : (N : ℝ)/2 < retainedDimension N m d ε := by
  have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hlog := Real.log_pos hm'
  have hlow := Real.log_nonneg hd'
  have hdn : 4 * Real.log d ≤ Real.log m := by
    have hh := Real.log_le_log (pow_pos (zero_lt_one.trans_le hd') 4)
      (by exact_mod_cast hmd : (d : ℝ)^4 ≤ m)
    simpa [Real.log_pow] using hh
  have hmn : 4 * Real.log 2 ≤ Real.log m := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
      (by exact_mod_cast (show 2^4 ≤ m from hm) : (2:ℝ)^4 ≤ m)
    simpa [Real.log_pow] using hh
  have hsq : (8:ℝ)/9 ≤ 1-ε^2 := by nlinarith
  have ht : ε ≤ Real.sqrt (1 - ε^2) := by
    exact (Real.le_sqrt hε (by linarith)).mpr (by linarith)
  have hs := Real.sqrt_pos.mpr (by linarith : 0 < 1 - ε^2)
  have hl := Real.log_le_log (show 0 < 1 + ε / Real.sqrt (1-ε^2) by positivity)
    (show 1 + ε / Real.sqrt (1-ε^2) ≤ 2 by linarith [div_le_one_of_le₀ ht hs.le])
  unfold retainedDimension
  rw [lt_div_iff₀ (by positivity : 0 < Real.log m + Real.log d)]
  have hh : (Real.log m + Real.log d) / 2 <
      (1 - ε^2) * (Real.log m - Real.log (1 + ε / Real.sqrt (1-ε^2))) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ Real.log m -
      Real.log (1 + ε / Real.sqrt (1-ε^2)) by linarith)]
  linarith [mul_lt_mul_of_pos_left hh (show (0 : ℝ) < N by positivity)]

private theorem bit_rounding {n x y : ℕ} {r : ℝ}
    (hr : (2 : ℝ)^n/2 < r) (h : r ≤ (2 : ℝ)^x * 2^y) : n ≤ x+y := by
  by_contra! hlt
  have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show x+y+1 ≤ n from hlt)
  rw [pow_succ, pow_add] at hle
  linarith

/-- At most one third relative Frobenius error preserves the full integer
bit bound for an exact decoder when m ≥ 16 and d⁴ ≤ m. -/
theorem physical_merge_bits {H : Type*} [Group H] [MulAction H I] (o : I)
    (reach : Function.Surjective (fun g : H => g • o))
    {D : I → I → I} (hD : RecordMerge.Exact H o D)
    (hm : 16 ≤ m) (hd : 0 < d) (hmd : d^4 ≤ m)
    (A G : I → I → I → ℤ) (E : I → I → I → ℝ)
    (ha : ∀ i j k, triangle a b c i j k = (A i j k : ℝ) / d)
    (h : ∀ i j k, triangle a b c i j k + (m : ℝ) * G i j k + E i j k =
      if D i j = k then 1 else 0)
    (hE : ∑ i, ∑ j, ∑ k, (E i j k)^2 ≤ (1/3 : ℝ)^2 * (Fintype.card I : ℝ)^2)
    {n x y z : ℕ} (hi : Fintype.card I = 2^n) (hx : Fintype.card X = 2^x)
    (hy : Fintype.card Y = 2^y) (hz : Fintype.card Z = 2^z) :
    n ≤ x + y ∧ n ≤ y + z ∧ n ≤ z + x ∧ 3*n ≤ 2*(x+y+z) := by
  have hr := retain_over_half _ (Fintype.card_pos (α := I)) hm hd hmd
    (by norm_num : (0:ℝ) ≤ 1/3) le_rfl
  obtain ⟨h₁,h₂,h₃⟩ := robust_merge_dimensions o reach hD (by omega : 1 < m) hd A G E ha h
    (by norm_num) (by norm_num) hE
  simp only [hi, hx, hy, hz, Nat.cast_pow, Nat.cast_ofNat] at hr h₁ h₂ h₃
  have hxy := bit_rounding hr h₁
  have hyz := bit_rounding hr h₂
  have hzx := bit_rounding hr h₃
  omega

end
end TongWorld.ArithmeticCuts
