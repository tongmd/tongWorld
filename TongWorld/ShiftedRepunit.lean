import TongWorld.ShiftedDigit
import Mathlib.Data.Fin.Rev

/-! # Prescribing the residue of a shifted repunit denominator -/

namespace TongWorld.ArithmeticCuts

variable {N B m h M : ℕ}

/-- A single product for cyclic addition using the repunit plus a
multiple of m. The shift stays fixed while the base grows. -/
theorem shifted_product {ε : ℝ} (hN : 2 ≤ N) (hB : 2 ≤ B)
    (hmB : B ≡ 1 [MOD m]) (hh : m ∣ h)
    (hscale : ((h:ℝ)+1)*(1+2*(h:ℝ))^(3*(N-1))*N ≤ (B:ℝ)*ε) :
    CyclicFeasible N m (cyclicRepunit N B + h) ε := by
  have hn : 0 < N := by omega
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  letI : NeZero N := ⟨hn.ne'⟩
  let kexp (i j k : Fin N) := i.val+j.val+k.rev.val
  have hdecode (i j k : Fin N) : cyclicDecoder i j = k ↔ kexp i j k % N = N-1 := by
    let perm := Fin.revPerm.trans (Equiv.addLeft (cyclicDecoder i j))
    have hval (u : Fin N) : (perm u).val = kexp i j u % N := by
      change (i + j + u.rev).val = _
      rw [Fin.val_add, Fin.val_add, Nat.mod_add_mod]
    have htop : (perm (cyclicDecoder i j)).val = N-1 := by
      let x := cyclicDecoder i j
      change (x + x.rev).val = N-1
      rw [Fin.val_add, Fin.val_rev, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [← hval k]
    exact ⟨fun h => h ▸ htop, fun h => perm.injective (Fin.ext (htop.trans h.symm))⟩
  choose G hG using fun i j k : Fin N => shifted_digit hN hB hmB hh (kexp i j k)
  let E (i j k : Fin N) : ℝ := (if cyclicDecoder i j = k then 1 else 0) -
    ((B:ℝ)^(kexp i j k)/((cyclicRepunit N B:ℝ)+h) + (m:ℝ)*G i j k)
  have hbound (i j k : Fin N) : |E i j k| ≤ ε/N := by
    unfold E
    rw [abs_sub_comm]
    simp only [hdecode]
    refine (hG i j k).trans ?_
    have hk : kexp i j k ≤ 3*(N-1) := by unfold kexp; omega
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by simp : 1 ≤ 1 + 2*(h:ℝ)) hk) (by positivity : 0 ≤ ((h:ℝ)+1)/B)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hn', mul_comm ε]
    exact hscale
  refine ⟨Nat.add_pos_left (cyclic_repunit_pos hn) h,
    fun i => (B:ℝ)^i.val, fun j => (B:ℝ)^j.val,
    fun k => (B:ℝ)^k.rev.val / ((cyclicRepunit N B:ℝ)+h),
    fun i j k => (B:ℤ)^(kexp i j k), G, E, ?_, ?_, ?_⟩
  · intro i j k
    rw [← mul_div_assoc, ← pow_add, ← pow_add, Int.cast_pow, Int.cast_natCast, Nat.cast_add]
  · intro i j k
    rw [← mul_div_assoc, ← pow_add, ← pow_add]
    exact add_sub_cancel _ _
  · calc
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, ∑ _k : Fin N, (ε/N)^2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => ?_
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbound i j k) 2
      _ = (N:ℝ)*ε^2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast hn) (by decide))
          (sq_nonneg _)

/-- Any shift divisible by m can be retained modulo any fixed positive
multiple M of m without increasing the exponent of reciprocal tolerance. -/
theorem shifted_repunit (hN : 2 ≤ N) (hm : 2 ≤ m) (hh : m ∣ h)
    (hmM : m ∣ M) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, CyclicFeasible N m d ε ∧ d ≡ N+h [MOD M] ∧
        (d:ℝ)*ε^(N-1) ≤ C := by
  let A := ((h:ℝ)+1)*(1+2*(h:ℝ))^(3*(N-1))*N
  have hn : 0 < N := by omega
  have ha : 0 < A := by unfold A; positivity
  refine ⟨((N:ℝ)+h)*(A+M+1)^(N-1),by positivity,fun ε he hu => ?_⟩
  let k := ⌈A/(ε*M)⌉₊
  let B := 1+M*k
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hB : 2 ≤ B := by
    have hmk := Nat.le_mul_of_pos_right M hk
    have hm' := hm.trans (Nat.le_of_dvd hM hmM)
    unfold B
    omega
  have hcon : B ≡ 1 [MOD M] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ B)).mpr
    simp [B]
  have hmul : (B:ℝ)*ε = ε + (k:ℝ)*(ε*M) := by
    unfold B
    push_cast
    ring
  have hlo : A ≤ (B:ℝ)*ε := by
    rw [hmul]
    exact ((div_le_iff₀ (by positivity)).mp
      (Nat.le_ceil (A/(ε*M)))).trans (le_add_of_nonneg_left he.le)
  refine ⟨cyclicRepunit N B+h, shifted_product hN hB (hcon.of_dvd hmM) hh hlo,?_,?_⟩
  · have hres (n : ℕ) : cyclicRepunit n B ≡ n [MOD M] := by
      induction n with
      | zero => simp [cyclicRepunit,Nat.ModEq]
      | succ n ih =>
        unfold cyclicRepunit at *
        rw [Finset.sum_range_succ]
        simpa only [one_pow] using ih.add (hcon.pow n)
    exact (hres N).add_right h
  · have hhi : (B:ℝ)*ε ≤ A+M+1 := by
      have hlt := mul_lt_mul_of_pos_right
        (show (k:ℝ) < A/(ε*M)+1 from Nat.ceil_lt_add_one (by positivity))
        (show 0 < ε*M by positivity)
      rw [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at hlt
      linarith only [hmul,hu,hlt,mul_le_of_le_one_left (Nat.cast_nonneg M : 0 ≤ (M:ℝ)) hu]
    have hden : cyclicRepunit N B + h ≤ (N+h)*B^(N-1) := by
      rw [add_mul]
      exact Nat.add_le_add (repunit_le hn hB) (Nat.le_mul_of_pos_right h (by positivity))
    calc
      _ ≤ ((N:ℝ)+h)*(B:ℝ)^(N-1)*ε^(N-1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hden) (by positivity)
      _ = ((N:ℝ)+h)*((B:ℝ)*ε)^(N-1) := by rw [mul_assoc,mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhi _) (by positivity)

end TongWorld.ArithmeticCuts
