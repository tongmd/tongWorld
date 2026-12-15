import TongWorld.CyclicPrecision

/-!
# Packing arbitrary finite tensors with a coprime denominator

For each output index, pack one column of N² digits in radix B. Multiplying
by the two input factors shifts a chosen digit to the end of a period. The
other digits contribute an integral multiple of the modulus and a geometric
remainder. All columns use the same denominator.
-/

namespace TongWorld.ArithmeticCuts
noncomputable section

variable {L B m N : ℕ}

/-- The geometric denominator for a column of N² base-5m digits. -/
def universalDenominator (N m : ℕ) : ℕ := (5*m)^(N^2) - 1

private def packedColumn (B : ℕ) (t : Fin L → Fin m) : ℤ :=
  ∑ q, ((t q).val : ℤ) * (B : ℤ)^q.val

/-- Shifting exponents permutes the geometric weights, so the residual is
bounded uniformly in the column length. -/
private theorem shifted_remainder_bound (hL : 0 < L) (hB : 2*m + 1 < B)
    (t : Fin L → Fin m) (σ : Equiv.Perm (Fin L)) :
    (∑ q, ((t q).val : ℝ) * (B : ℝ)^(σ q).val) / ((B : ℝ)^L - 1) < 1/2 := by
  have h : (2 : ℝ)*m + 1 < B := by exact_mod_cast hB
  have hb : 1 < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  have hd := sub_pos.mpr (one_lt_pow₀ hb hL.ne')
  calc
    _ ≤ (∑ q, (m : ℝ) * (B : ℝ)^(σ q).val) / ((B : ℝ)^L - 1) := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact Finset.sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (t q).isLt.le) (by positivity)
    _ = (m : ℝ) / ((B : ℝ) - 1) := by
      rw [← Finset.mul_sum, Equiv.sum_comp σ (fun q => (B : ℝ)^q.val),
        Fin.sum_univ_eq_sum_range (fun q => (B : ℝ)^q) L, geom_sum_eq hb.ne']
      field_simp [hd.ne', (sub_pos.mpr hb).ne']
      ring
    _ < 1/2 := by rw [div_lt_iff₀ (sub_pos.mpr hb)]; linarith

/-- Multiplication by B^(L-p) reads digit p, up to a multiple of m and
a residual smaller than half a unit. -/
private theorem packedColumn_decode (hL : 0 < L) (hB : 2*m + 1 < B) (hmB : m ∣ B)
    (t : Fin L → Fin m) (p : Fin L) :
    ∃ g : ℤ, |((t p).val : ℝ) - ((packedColumn B t : ℝ) * (B : ℝ)^(L-p.val) /
        ((B : ℝ)^L - 1) + (m : ℝ) * g)| < 1/2 := by
  letI : NeZero L := ⟨hL.ne'⟩
  let σ := Equiv.subRight p
  have hr (q : Fin L) : (q.val + (L-p.val)) % L = (σ q).val := by
    rw [Equiv.subRight_apply, Fin.coe_sub, Nat.add_comm q.val]
  have hz (q : Fin L) : (σ q).val = 0 ↔ q = p := by
    rw [← Fin.val_zero L, ← Fin.ext_iff, Equiv.subRight_apply, sub_eq_zero]
  choose g hg using fun q : Fin L =>
    cyclic_digit hL (show 2 ≤ B by omega) hmB (q.val + (L-p.val)) (by omega)
  have term (q : Fin L) :
      ((t q).val : ℝ) * (B : ℝ)^q.val * (B : ℝ)^(L-p.val) / ((B : ℝ)^L - 1) +
          (m : ℝ) * (((t q).val : ℤ) * g q : ℤ) =
        (if q = p then ((t q).val : ℝ) else 0) +
          ((t q).val : ℝ) * (B : ℝ)^(σ q).val / ((B : ℝ)^L - 1) := by
    have he := hg q
    simp only [hr, hz] at he
    rw [Int.cast_mul, Int.cast_natCast, mul_assoc, ← pow_add,
      ← show ((t q).val : ℝ) * (if q = p then 1 else 0) =
        (if q = p then ((t q).val : ℝ) else 0) by simp [mul_ite], ← he]
    ring
  refine ⟨∑ q, ((t q).val : ℤ) * g q, ?_⟩
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun q _ => term q)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq',
    ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, ← Int.cast_sum, ← Finset.sum_div] at hs
  have hb : 1 < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  have hd := sub_pos.mpr (one_lt_pow₀ hb hL.ne')
  have hp : (packedColumn B t : ℝ) = ∑ q, ((t q).val : ℝ) * (B : ℝ)^q.val := by
    simp [packedColumn]
  rw [hp, hs, abs_sub_comm, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact shifted_remainder_bound hL hB t σ

/-- Every tensor of residues has a single-product approximation with
entrywise error below 1/2 after integral corrections divisible by m.
The same positive denominator, coprime to m, works for all tensors. -/
theorem universal_packing (hN : 0 < N) (hm : 2 ≤ m) (T : Fin N → Fin N → Fin N → Fin m) :
    0 < universalDenominator N m ∧ Nat.Coprime (universalDenominator N m) m ∧
    ∃ (a b c : Fin N → ℝ) (A G : Fin N → Fin N → Fin N → ℤ), ∀ i j k,
      a i * b j * c k = (A i j k : ℝ) / universalDenominator N m ∧
      |((T i j k).val : ℝ) - (a i * b j * c k + (m : ℝ) * G i j k)| < 1/2 := by
  let L := N*N
  let B := 5*m
  have hL : 0 < L := Nat.mul_pos hN hN
  have hB : 2*m + 1 < B := by unfold B; omega
  have hmB : m ∣ B := dvd_mul_left _ _
  have hpow := Nat.one_lt_pow hL.ne' (show 1 < B by omega)
  have hd : universalDenominator N m = B^L - 1 := by rw [universalDenominator, sq]
  have hd' : (universalDenominator N m : ℝ) = (B : ℝ)^L - 1 := by
    rw [hd, Nat.cast_sub hpow.le, Nat.cast_pow, Nat.cast_one]
  let t := fun (k : Fin N) (q : Fin L) =>
    T (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1 k
  let P := fun k => packedColumn B (t k)
  let p := fun (i j : Fin N) => finProdFinEquiv (j,i)
  choose G hG using fun i j k : Fin N => packedColumn_decode hL hB hmB (t k) (p i j)
  let a := fun i : Fin N => (B : ℝ)^(N-1-i.val)
  let b := fun j : Fin N => (B : ℝ)^(N*(N-1-j.val))
  let c := fun k => (B : ℝ) * P k / ((B : ℝ)^L - 1)
  have hprod (i j k : Fin N) :
      a i * b j * c k = (P k : ℝ) * (B : ℝ)^(L-(p i j).val) / ((B : ℝ)^L - 1) := by
    have he : (N-1-i.val) + N*(N-1-j.val) + 1 = L - (p i j).val := by
      have hj := Nat.mul_le_mul_left N (show j.val+1 ≤ N from j.isLt)
      rw [Nat.mul_add, Nat.mul_one] at hj
      change (N-1-i.val) + N*(N-1-j.val) + 1 = N*N - (i.val + N*j.val)
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
      omega
    unfold a b c
    rw [← mul_div_assoc, ← pow_add, ← he, pow_succ]
    ring
  refine ⟨by omega, hd.symm ▸ cyclic_denominator_coprime hL (by omega : 2 ≤ B) hmB,
    a, b, c, fun i j k => P k * (B : ℤ)^(L-(p i j).val), G, ?_⟩
  intro i j k
  rw [hprod]
  constructor
  · rw [hd', Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  · simpa only [P, t, p, Equiv.symm_apply_apply] using hG i j k

end
end TongWorld.ArithmeticCuts
