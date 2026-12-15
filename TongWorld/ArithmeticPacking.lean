import TongWorld.ArithmeticDegeneration

/-!
# Collapse of a comparison with unrestricted denominators

Fix any modulus m > 1. Use exponents spaced according to the mixed-radix
address of an entry. Every higher digit is a multiple of m, every lower
digit tends to zero. The surviving digit is the prescribed entry. The
denominators here grow and share factors with m.
-/

namespace TongWorld.ArithmeticCuts.Packing
open Filter
open scoped Classical
noncomputable section

private def radix (m n : ℕ) := m * (n+1)

private def upper (m n p q : ℕ) (v : ℤ) : ℤ :=
  if p < q then -v * (n+1 : ℕ) * (radix m n : ℤ)^(q-p-1) else 0

private def lower (m n L p q : ℕ) (v : ℤ) : ℤ :=
  if q < p then -v * (radix m n : ℤ)^(L-(p-q)) else 0

private theorem radix_pos {m : ℕ} (hm : 1 < m) (n : ℕ) : 0 < (radix m n : ℝ) := by
  unfold radix
  positivity

private theorem low_digit {m : ℕ} (hm : 1 < m) (n L p q : ℕ) (hp : p ≤ L) (v : ℤ) :
    ((radix m n : ℝ)^L)⁻¹ * (lower m n L p q v : ℝ) =
      if q < p then -(v : ℝ) * ((radix m n : ℝ)⁻¹)^(p-q) else 0 := by
  unfold lower
  split
  · push_cast
    have h := (radix_pos hm n).ne'
    rw [inv_pow, pow_sub₀ _ h (show p-q ≤ L by omega)]
    field_simp; ring
  · simp

private theorem extract {m : ℕ} (hm : 1 < m) (n L p q : ℕ) (hp : p ≤ L) (v : ℤ) :
    (v : ℝ) * (radix m n : ℝ)^q / (radix m n : ℝ)^p +
      (m : ℝ) * (upper m n p q v : ℝ) +
      ((radix m n : ℝ)^L)⁻¹ * (lower m n L p q v : ℝ) =
      if q = p then (v : ℝ) else (0 : ℝ) := by
  have h := (radix_pos hm n).ne'
  rw [low_digit hm n L p q hp]
  unfold upper
  rcases lt_trichotomy q p with hq | rfl | hq
  · rw [if_neg (not_lt.mpr hq.le), if_pos hq, if_neg hq.ne, inv_pow, pow_sub₀ _ h hq.le]
    push_cast
    field_simp
  · simp [h]
  · rw [if_pos hq, if_neg (not_lt.mpr hq.le), if_neg hq.ne']
    push_cast
    have hpow : (radix m n : ℝ)^q =
        (radix m n : ℝ)^p * (radix m n : ℝ)^(q-p-1) * radix m n := by
      rw [← pow_add, ← pow_succ, show p+(q-p-1)+1 = q by omega]
    rw [hpow]
    have hr : (radix m n : ℝ) = (m : ℝ) * (n+1) := by simp [radix]
    field_simp
    rw [hr]
    ring

private theorem radix_inv_zero {m : ℕ} (hm : 1 < m) :
    Tendsto (fun n => (radix m n : ℝ)⁻¹) atTop (nhds 0) := by
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop.2
  intro a
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop a] with n hn
  exact hn.trans (by exact_mod_cast (show n ≤ radix m n from
    (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ (by omega))))

variable {A : Type*} [Fintype A]

private def packed (T : A → ℤ) (r : A → ℕ) (m n : ℕ) : ℝ :=
  ∑ i, (T i : ℝ) * (radix m n : ℝ)^(r i)

private def highPart (T : A → ℤ) (r : A → ℕ) (m n p : ℕ) : ℤ :=
  ∑ i, upper m n p (r i) (T i)

private def lowPart (T : A → ℤ) (r : A → ℕ) (m n L p : ℕ) : ℤ :=
  ∑ i, lower m n L p (r i) (T i)

private theorem decode {m : ℕ} (hm : 1 < m) (T : A → ℤ) (r : A → ℕ)
    (hr : Function.Injective r) (n L : ℕ) (i : A) (hi : r i ≤ L) :
    packed T r m n / (radix m n : ℝ)^(r i) + (m : ℝ) * (highPart T r m n (r i) : ℝ)
      + ((radix m n : ℝ)^L)⁻¹ * (lowPart T r m n L (r i) : ℝ) = T i := by
  rw [packed, div_eq_mul_inv, Finset.sum_mul]
  simp only [← div_eq_mul_inv, highPart, lowPart, Int.cast_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp_rw [extract hm n L (r i) _ hi, hr.eq_iff]
  simp

private theorem lowPart_limit {m : ℕ} (hm : 1 < m) (T : A → ℤ) (r : A → ℕ)
    (L p : ℕ) (hp : p ≤ L) :
    Tendsto (fun n => ((radix m n : ℝ)^L)⁻¹ * (lowPart T r m n L p : ℝ)) atTop (nhds 0) := by
  simp only [lowPart, Int.cast_sum, Finset.mul_sum, low_digit hm _ L p _ hp]
  have hz : ∑ _i : A, (0 : ℝ) = 0 := by simp
  rw [← hz]
  refine tendsto_finset_sum _ fun i _ => ?_
  by_cases h : r i < p
  · simpa [h, zero_pow (show p - r i ≠ 0 by omega)] using
      ((radix_inv_zero hm).pow (p-r i)).const_mul (-(T i : ℝ))
  · simp [h, tendsto_const_nhds]

variable {I : Type*} [Fintype I]

private def digit (i : I) := ((Fintype.equivFin I) i).val

private def address (w : I × I × I) : ℕ :=
  digit w.1 + Fintype.card I * (digit w.2.1 + Fintype.card I * digit w.2.2)

private theorem radix_unique {i j : I} {p q : ℕ}
    (h : digit i + Fintype.card I * p = digit j + Fintype.card I * q) :
    i = j ∧ p = q := by
  have hi : digit i < Fintype.card I := ((Fintype.equivFin I) i).isLt
  have hj : digit j < Fintype.card I := ((Fintype.equivFin I) j).isLt
  have he := congrArg (· % Fintype.card I) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  rw [he] at h
  exact ⟨(Fintype.equivFin I).injective (Fin.ext he),
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card I) (Nat.add_left_cancel h)⟩

private theorem address_injective : Function.Injective (address (I := I)) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
  simp only [address] at h
  obtain ⟨rfl,h₁⟩ := radix_unique h
  obtain ⟨rfl,h₂⟩ := radix_unique h₁
  have : k = k' := (Fintype.equivFin I).injective (Fin.ext h₂)
  rw [this]

/-- A single product, with no transmitted index, gives an arbitrarily good
approximation modulo m to every integer tensor on a finite alphabet.
The grid is common to all entries at each stage and tends to zero.
No bounds are imposed on the denominators or the modular correction. -/
theorem rank_one_modular_limit {m : ℕ} (hm : 1 < m) (T : I → I → I → ℤ) :
    ∃ (a b c : ℕ → I → Unit → Unit → ℝ) (g e : ℕ → I → I → I → ℤ) (δ : ℕ → ℝ),
      (∀ n, 0 < δ n) ∧ Tendsto δ atTop (nhds 0) ∧
      (∀ n i j k, triangle (a n) (b n) (c n) i j k + (m : ℝ) * g n i j k +
        δ n * e n i j k = T i j k) ∧
      Tendsto (fun n => physicalMass (δ n) (e n)) atTop (nhds 0) := by
  let U : I × I × I → ℤ := fun w => T w.1 w.2.1 w.2.2
  let d := Fintype.card I
  let L := Finset.univ.sup (address (I := I)) + 1
  have hL (w : I × I × I) : address w ≤ L :=
    Nat.le_succ_of_le (Finset.le_sup (f := address) (Finset.mem_univ w))
  refine ⟨fun n i _ _ => packed U address m n / (radix m n : ℝ)^(digit i),
    fun n j _ _ => ((radix m n : ℝ)^(d * digit j))⁻¹,
    fun n k _ _ => ((radix m n : ℝ)^(d * (d * digit k)))⁻¹,
    fun n i j k => highPart U address m n (address (i,j,k)),
    fun n i j k => lowPart U address m n L (address (i,j,k)),
    fun n => ((radix m n : ℝ)^L)⁻¹, fun n => inv_pos.mpr (pow_pos (radix_pos hm n) _), ?_, ?_, ?_⟩
  · simpa only [inv_pow, zero_pow (show L ≠ 0 by unfold L; omega)] using (radix_inv_zero hm).pow L
  · intro n i j k
    have h := decode hm U address address_injective n L (i,j,k) (hL _)
    have hr : address (i,j,k) = digit i + d * digit j + d * (d * digit k) := by
      unfold address d
      ring
    rw [hr, pow_add, pow_add] at h
    simp only [triangle, Fintype.sum_unique, hr, div_eq_mul_inv, mul_inv, mul_assoc] at h ⊢
    exact h
  · have hz : (∑ _i : I, ∑ _j : I, ∑ _k : I, (0 : ℝ)^2) = 0 := by simp
    rw [← hz]
    unfold physicalMass
    exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      tendsto_finset_sum _ fun k _ => (lowPart_limit hm U address L _ (hL (i,j,k))).pow 2

end
end TongWorld.ArithmeticCuts.Packing
