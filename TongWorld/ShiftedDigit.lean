import TongWorld.RepunitDigit

/-! # Reducing a power against a shifted repunit

The extra term in the denominator changes a wrap of the exponent into
a linear combination of two smaller powers. When the shift is divisible
by the modulus, the target digit survives this change.
-/

namespace TongWorld.ArithmeticCuts

variable {N B m h : ℕ}

private theorem shifted_geom :
    ((B:ℝ)-1) * (cyclicRepunit N B:ℝ) = (B:ℝ)^N - 1 := by
  simp only [cyclicRepunit, Nat.cast_sum, Nat.cast_pow, mul_geom_sum]

/-- The normalized powers below the first wrap approximate the top digit. -/
private theorem shifted_base (hN : 2 ≤ N) (hB : 2 ≤ B) {k : ℕ} (hk : k < N) :
    |(B:ℝ)^k / ((cyclicRepunit N B:ℝ)+h) - (if k = N-1 then 1 else 0)| ≤
      ((h:ℝ)+1)/B := by
  let Q : ℝ := (cyclicRepunit N B:ℝ)+h
  have hlo (r : ℕ) (hr : r < N) : (B:ℝ)^r ≤ Q := by
    calc
      _ ≤ (cyclicRepunit N B:ℝ) := by
        exact_mod_cast (Finset.single_le_sum (f := fun i => B^i)
          (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hr))
      _ ≤ _ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hb : 0 < (B:ℝ) := by positivity
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) (hlo k hk)
  change |(B:ℝ)^k / Q - _| ≤ _
  split
  · rename_i htop
    have hBQ : (B:ℝ) ≤ Q := by simpa using hlo 1 hN
    have hm : (B:ℝ) * (Q - (B:ℝ)^k) = (cyclicRepunit N B:ℝ) - 1 + B*(h:ℝ) := by
      rw [mul_sub, ← pow_succ', show k+1 = N by omega]
      unfold Q
      linear_combination shifted_geom (N := N) (B := B)
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hq).mpr (hlo k hk))),
      neg_sub, show 1-(B:ℝ)^k/Q = (Q-(B:ℝ)^k)/Q by rw [sub_div, div_self hq.ne'],
      div_le_div_iff₀ hq hb,
      mul_comm _ (B:ℝ),hm]
    have hr : (cyclicRepunit N B:ℝ) ≤ Q := le_add_of_nonneg_right (Nat.cast_nonneg _)
    linarith only [hr,mul_le_mul_of_nonneg_right hBQ (Nat.cast_nonneg h : 0 ≤ (h:ℝ))]
  · rename_i hlow
    rw [sub_zero, abs_of_nonneg (by positivity), div_le_div_iff₀ hq hb, ← pow_succ]
    exact (hlo (k+1) (by omega)).trans
      (le_mul_of_one_le_left hq.le (le_add_of_nonneg_left (Nat.cast_nonneg _)))

/-- One wrap modulo the shifted repunit. The last term is a multiple
of m when B is congruent to one modulo m. -/
private theorem shifted_wrap (hN : 2 ≤ N) (k : ℕ) :
    let Q := (cyclicRepunit N B:ℝ)+h
    (B:ℝ)^(k+N) / Q =
      ((h:ℝ)+1)*((B:ℝ)^k/Q) - (h:ℝ)*((B:ℝ)^(k+1)/Q) + ((B:ℝ)-1)*(B:ℝ)^k := by
  have hr : 0 < (cyclicRepunit N B:ℝ) := by
    exact_mod_cast cyclic_repunit_pos (B := B) (by omega : 0 < N)
  dsimp only
  rw [pow_add, pow_succ]
  field_simp
  linear_combination -(B:ℝ)^k * shifted_geom (N := N) (B := B)

/-- The error grows by a factor of at most 1+2h at each reduction.
Only exponents up to 3(N−1) occur in the product for cyclic addition. -/
theorem shifted_digit (hN : 2 ≤ N) (hB : 2 ≤ B)
    (hmB : B ≡ 1 [MOD m]) (hh : m ∣ h) (k : ℕ) :
    ∃ g : ℤ, |(B:ℝ)^k / ((cyclicRepunit N B:ℝ)+h) + (m:ℝ)*g -
      (if k%N = N-1 then 1 else 0)| ≤
      ((h:ℝ)+1)/B * (1+2*(h:ℝ))^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < N
    · refine ⟨0,?_⟩
      rw [Int.cast_zero, mul_zero, add_zero, Nat.mod_eq_of_lt hk]
      exact (shifted_base (h := h) hN hB hk).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
    obtain ⟨r,rfl⟩ : ∃ r, k = r+N := ⟨k-N, (Nat.sub_add_cancel (by omega)).symm⟩
    obtain ⟨g,hg⟩ := ih r (by omega)
    obtain ⟨g',hg'⟩ := ih (r+1) (by omega)
    obtain ⟨a,ha⟩ := Nat.modEq_iff_dvd.mp hmB.symm
    obtain ⟨b,hb⟩ := hh
    have ha' : (B:ℝ)-1 = (m:ℝ)*a := by exact_mod_cast ha
    have hb' : (h:ℝ) = (m:ℝ)*b := by exact_mod_cast hb
    let z (i : ℕ) : ℤ := if i%N = N-1 then 1 else 0
    let e (i : ℕ) (u : ℤ) : ℝ :=
      (B:ℝ)^i / ((cyclicRepunit N B:ℝ)+h) + (m:ℝ)*u - z i
    let w := ((h:ℤ)+1)*g - (h:ℤ)*g' - a*(B:ℤ)^r - (b:ℤ)*(z r - z (r+1))
    have hstep : e (r+N) w = ((h:ℝ)+1)*e r g - (h:ℝ)*e (r+1) g' := by
      have hz : z (r+N) = z r := by simp [z]
      unfold e w
      rw [hz, shifted_wrap (h := h) hN r]
      push_cast
      rw [ha',hb']
      ring
    let L := 1+2*(h:ℝ)
    let D := ((h:ℝ)+1)/B
    have hl : 1 ≤ L := by unfold L; simp
    have hd : 0 ≤ D := by unfold D; positivity
    have hge : |e r g| ≤ D * L^r := by simpa [e,z,D,L] using hg
    have hge' : |e (r+1) g'| ≤ D * L^(r+1) := by simpa [e,z,D,L] using hg'
    have hle := hge.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl (show r ≤ r+1 by omega)) hd)
    suffices hw : |e (r+N) w| ≤ D * L^(r+N) from ⟨w,by simpa [e,z,D,L] using hw⟩
    rw [hstep]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (h:ℝ)+1),
      abs_of_nonneg (Nat.cast_nonneg h : 0 ≤ (h:ℝ))]
    refine (add_le_add (mul_le_mul_of_nonneg_left hle (by positivity))
      (mul_le_mul_of_nonneg_left hge' (by positivity))).trans ?_
    calc
      _ = D * L^(r+1+1) := by rw [pow_succ L (r+1)]; unfold L; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) hd

end TongWorld.ArithmeticCuts
