import TongWorld.BlockRadix

/-!
# An extra identity coordinate at the same denominator

The first K rows have geometric left factors. In the final row the left
factor is the denominator itself. This row is exact modulo m. Every column
of the error, including the added one, has the same squared norm.
-/

namespace TongWorld.ArithmeticCuts
noncomputable section

variable {N R K B m : ℕ} {ε : ℝ}

/-- The nonzero part of each error column is a cyclic shift of the same vector. -/
def shortRadixError (K B : ℕ) : Matrix (Fin (K+1)) (Fin (K+1)) ℝ :=
  Matrix.of fun i k => if i.val < K then
    - (B:ℝ)^((i.val + K - k.val) % K) / ((B:ℝ)^K - 1) else 0

/-- All K+1 columns have the same squared error as one row of the cyclic
construction of size K. -/
theorem short_radix_column (hK : 0 < K) (hB : 2 ≤ B) (k : Fin (K+1)) :
    (∑ i, shortRadixError K B i k ^ 2) =
      ((B:ℝ)^K + 1) / (((B:ℝ)^K - 1) * ((B:ℝ)^2 - 1)) := by
  letI : NeZero K := ⟨hK.ne'⟩
  let f (i : Fin K) := (- (B:ℝ)^i.val / ((B:ℝ)^K - 1)) ^ 2
  let σ := Equiv.addRight (⟨(K - k.val) % K, Nat.mod_lt _ hK⟩ : Fin K)
  have hp (i : Fin K) : (σ i).val = (i.val + K - k.val) % K := by
    change (i.val + (K - k.val) % K) % K = _
    rw [Nat.add_mod_mod, Nat.add_sub_assoc (show k.val ≤ K by omega)]
  calc
    _ = ∑ i : Fin K, f (σ i) := by
      rw [Fin.sum_univ_castSucc]
      have hz : shortRadixError K B (Fin.last K) k = 0 := by simp [shortRadixError]
      rw [hz, zero_pow (by decide : 2 ≠ 0), add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp [shortRadixError, i.isLt, f, hp]
    _ = ∑ i, f i := Equiv.sum_comp σ f
    _ = ∑ i, cyclicError B (0 : Fin K) 0 i ^ 2 :=
      (Equiv.sum_comp (cyclicResiduePerm (0 : Fin K) 0) f).symm
    _ = _ := cyclic_energy_pair 0 0 hK hB

theorem short_radix_energy (hK : 0 < K) (hB : 2 ≤ B) :
    (∑ i, ∑ k, shortRadixError K B i k ^ 2) =
      ((K:ℝ) + 1) * ((B:ℝ)^K + 1) / (((B:ℝ)^K - 1) * ((B:ℝ)^2 - 1)) := by
  rw [Finset.sum_comm]
  simp_rw [short_radix_column hK hB]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_div_assoc]

theorem short_radix_energy_le (hK : 0 < K) (hB : 2 ≤ B) :
    (∑ i, ∑ k, shortRadixError K B i k ^ 2) ≤
      (1 / ((B:ℝ) - 1))^2 * ((K+1:ℕ):ℝ) := by
  have hb : (1:ℝ) < B := by exact_mod_cast (show 1 < B from hB)
  have hn : (B:ℝ) ≤ (B:ℝ)^K := by
    simpa using pow_le_pow_right₀ hb.le (show 1 ≤ K from hK)
  have hs : 1 < (B:ℝ)^2 := one_lt_pow₀ hb (by decide)
  rw [short_radix_energy hK hB, div_pow, one_pow, Nat.cast_add, Nat.cast_one,
    div_mul_eq_mul_div, one_mul, div_le_div_iff₀
      (mul_pos (sub_pos.mpr (hb.trans_le hn)) (sub_pos.mpr hs))
      (pow_pos (sub_pos.mpr hb) 2)]
  apply sub_nonneg.mp
  convert mul_nonneg (mul_nonneg (show 0 ≤ 2 * ((K:ℝ) + 1) by positivity)
    (sub_nonneg.mpr hb.le)) (sub_nonneg.mpr hn) using 1
  ring

/-- With denominator B^K−1 a single product handles an identity matrix of
order K+1. Its last row has zero error and its last diagonal entry is one. -/
theorem short_radix_product (hK : 0 < K) (hB : 2 ≤ B) (hmB : m ∣ B) :
    let d := B^K - 1
    ∃ (u v : Fin (K+1) → ℝ) (A G : Matrix (Fin (K+1)) (Fin (K+1)) ℤ),
      (∀ i k, u i * v k = (A i k : ℝ) / d) ∧
      (∀ i k, u i * v k + (m:ℝ) * G i k + shortRadixError K B i k =
        (1 : Matrix (Fin (K+1)) (Fin (K+1)) ℝ) i k) := by
  letI : NeZero K := ⟨hK.ne'⟩
  let d := B^K - 1
  have hpow := Nat.one_lt_pow hK.ne' (show 1 < B from hB)
  have hd : (d:ℝ) = (B:ℝ)^K - 1 := by
    rw [show d = B^K - 1 from rfl, Nat.cast_sub hpow.le, Nat.cast_pow, Nat.cast_one]
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by unfold d; omega)
  let w (i : Fin (K+1)) : ℤ := if i.val < K then (B:ℤ)^i.val else (d:ℤ)
  let u (i : Fin (K+1)) := (w i : ℝ)
  let v (k : Fin (K+1)) := (B:ℝ)^(K-k.val) / d
  have last (k : Fin (K+1)) : u (Fin.last K) * v k = (B:ℝ)^(K-k.val) := by
    simp only [u, v, w, Fin.val_last, lt_self_iff_false, if_false, Int.cast_natCast]
    exact mul_div_cancel₀ _ hd0
  have hs (i k : Fin (K+1)) : ∃ g : ℤ,
      u i * v k + (m:ℝ) * g + shortRadixError K B i k =
        (1 : Matrix (Fin (K+1)) (Fin (K+1)) ℝ) i k := by
    rw [Matrix.one_apply]
    induction i using Fin.lastCases with
    | last =>
      rw [last]
      have hz : shortRadixError K B (Fin.last K) k = 0 := by simp [shortRadixError]
      simp only [hz, add_zero]
      by_cases hk : Fin.last K = k
      · subst k
        exact ⟨0, by simp⟩
      · have hk' : 0 < K - k.val := by
          have hne : K ≠ k.val := fun he => hk (Fin.ext he)
          omega
        obtain ⟨q,hq⟩ := hmB.trans (dvd_pow_self B hk'.ne')
        have hq' : (B:ℝ)^(K-k.val) = (m:ℝ) * q := by exact_mod_cast hq
        exact ⟨-(q:ℤ), by rw [if_neg hk, hq', Int.cast_neg, Int.cast_natCast]; ring⟩
    | cast i =>
      have hu : u i.castSucc = (B:ℝ)^i.val := by simp [u,w,i.isLt]
      rw [hu]
      induction k using Fin.lastCases with
      | last =>
        refine ⟨0, ?_⟩
        have hne : i.castSucc ≠ Fin.last K := fun he => i.isLt.ne (congrArg Fin.val he)
        simp [v, shortRadixError, hne, i.isLt, Nat.mod_eq_of_lt i.isLt, hd, neg_div, div_eq_mul_inv]
      | cast k =>
        obtain ⟨g,hg⟩ := cyclic_digit hK hB hmB (i.val + K - k.val) (by omega)
        have hiff : i.castSucc = k.castSucc ↔ (i.val + K - k.val) % K = 0 := by
          have hh := cyclicDecoder_eq_iff i 0 k
          simpa [cyclicDecoder, (Fin.castSucc_injective K).eq_iff] using hh
        refine ⟨g, ?_⟩
        simp only [v, shortRadixError, Matrix.of_apply, Fin.coe_castSucc, if_pos i.isLt,
          hd, ← mul_div_assoc, ← pow_add, ← Nat.add_sub_assoc k.isLt.le, hiff]
        exact hg
  choose G hG using hs
  refine ⟨u,v,Matrix.of (fun i k => w i * (B:ℤ)^(K-k.val)), Matrix.of G, ?_, hG⟩
  intro i k
  simp only [u, v, Matrix.of_apply, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_div_assoc]
  rfl

/-- Repeat the short product in R blocks, trimming the dimension if needed. -/
theorem short_radix_blocks (hK : 0 < K) (hsize : N ≤ R * (K+1)) (hB : 2 ≤ B)
    (hmB : m ∣ B) (hε : 1 / ((B:ℝ) - 1) ≤ ε) :
    let d := B^K - 1
    ∃ (A G : Matrix (Fin N) (Fin N) ℤ) (Z E : Matrix (Fin N) (Fin N) ℝ),
      0 < d ∧ Nat.Coprime d m ∧ Z.rank ≤ R ∧ (∀ i k, Z i k = (A i k : ℝ) / d) ∧
      (∀ i k, Z i k + (m:ℝ) * G i k + E i k = (1 : Matrix (Fin N) (Fin N) ℝ) i k) ∧
      (∑ i, ∑ k, (E i k)^2) ≤ ε^2 * (N:ℝ) := by
  obtain ⟨u,v,A,G,ha,h⟩ := short_radix_product hK hB hmB
  have hb : 1 < (B:ℝ) := by exact_mod_cast (show 1 < B from hB)
  have hE := (short_radix_energy_le hK hB).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (one_div_pos.mpr (sub_pos.mpr hb)).le hε 2) (Nat.cast_nonneg _))
  obtain ⟨A',G',Z,E,hz,ha',h',hE'⟩ := block_radix_transfer (Nat.succ_pos K) hsize
    u v A G (shortRadixError K B) ha h hE
  have hpow := Nat.one_lt_pow hK.ne' (show 1 < B from hB)
  exact ⟨A',G',Z,E,Nat.sub_pos_of_lt hpow,cyclic_denominator_coprime hK hB hmB,hz,ha',h',hE'⟩

/-- The rank-R cost for N ≤ R(K+1) needs only K powers of the chosen radix. -/
theorem short_radix_upper {N R K m : ℕ} {ε : ℝ}
    (hK : 0 < K) (hsize : N ≤ R * (K+1)) (hm : 2 ≤ m) (he : 0 < ε) :
    ∃ (d : ℕ) (A G : Matrix (Fin N) (Fin N) ℤ) (Z E : Matrix (Fin N) (Fin N) ℝ),
      0 < d ∧ Nat.Coprime d m ∧ Z.rank ≤ R ∧ (∀ i k, Z i k = (A i k : ℝ) / d) ∧
      (∀ i k, Z i k + (m:ℝ) * G i k + E i k = (1 : Matrix (Fin N) (Fin N) ℝ) i k) ∧
      (∑ i, ∑ k, (E i k)^2) ≤ ε^2 * (N:ℝ) ∧
      Real.log d ≤ (K:ℝ) * (Real.log (max (m:ℝ) ε⁻¹) + Real.log 3) := by
  obtain ⟨B,hB,hmB,hε,_,hle⟩ := cyclic_admissible_radix hm he
  obtain ⟨A,G,Z,E,hd,hc,hz,ha,h,hE⟩ := short_radix_blocks hK hsize hB hmB hε
  refine ⟨B^K-1,A,G,Z,E,hd,hc,hz,ha,h,hE,?_⟩
  have hp : 0 < max (m:ℝ) ε⁻¹ := lt_max_of_lt_right (by positivity)
  rw [← Real.log_mul hp.ne' (by norm_num), mul_comm (max _ _), ← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast hd)
  exact le_trans (show ((B^K-1:ℕ):ℝ) ≤ (B:ℝ)^K by exact_mod_cast Nat.sub_le (B^K) 1)
    (pow_le_pow_left₀ (Nat.cast_nonneg B) hle K)

end
end TongWorld.ArithmeticCuts
