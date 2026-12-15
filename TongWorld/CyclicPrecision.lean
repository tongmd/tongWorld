import TongWorld.CyclicDecoder
import TongWorld.CyclicEnergy
import TongWorld.PrecisionLower

/-!
# The denominator of a single product for cyclic addition

For a radix B divisible by the modulus m, the modulus of the geometric
series is B^N - 1, coprime to m. Reducing an exponent by N subtracts
a multiple of m until the exponent is N or smaller. The last positive
multiple of N contributes the desired unit instead.
-/

namespace TongWorld.ArithmeticCuts
noncomputable section

variable {N B m : ℕ}

theorem cyclic_denominator_coprime (hN : 0 < N) (hB : 2 ≤ B) (hmB : m ∣ B) :
    Nat.Coprime (B^N - 1) m := by
  have hpow := Nat.one_lt_pow hN.ne' (show 1 < B from hB)
  exact Nat.Coprime.of_dvd_right (hmB.trans (dvd_pow_self B hN.ne'))
    ((Nat.coprime_self_sub_left hpow.le).mpr (Nat.coprime_one_left _))

/-- One full turn of the exponent at positive quotient adds an integer
multiple of m. At the last turn the discarded term is exactly one. -/
theorem cyclic_digit (hN : 0 < N) (hB : 2 ≤ B) (hmB : m ∣ B)
    (p : ℕ) (hp : 0 < p) :
    ∃ g : ℤ, (B:ℝ)^p / ((B:ℝ)^N - 1) + (m:ℝ) * g +
      (- (B:ℝ)^(p % N) / ((B:ℝ)^N - 1)) = if p % N = 0 then 1 else 0 := by
  have hd : (B:ℝ)^N - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast (show 1 < B from hB)) hN.ne')).ne'
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases lt_trichotomy p N with h | rfl | h
    · refine ⟨0, ?_⟩
      simp [Nat.mod_eq_of_lt h, hp.ne', neg_div]
    · refine ⟨0, ?_⟩
      simp only [Nat.mod_self, pow_zero, Int.cast_zero, mul_zero, add_zero, if_true]
      field_simp
      ring
    · have hq : 0 < p - N := by omega
      obtain ⟨g, hg⟩ := ih (p-N) (by omega) hq
      obtain ⟨t, ht⟩ := hmB.trans (dvd_pow_self B hq.ne')
      have ht' : (B:ℝ)^(p-N) = (m:ℝ) * t := by exact_mod_cast ht
      have hr : p % N = (p-N) % N := by
        simpa only [Nat.sub_add_cancel h.le] using Nat.add_mod_right (p-N) N
      have hstep : (B:ℝ)^p / ((B:ℝ)^N - 1) =
          (B:ℝ)^(p-N) / ((B:ℝ)^N - 1) + (B:ℝ)^(p-N) := by
        have hpw : (B:ℝ)^p = (B:ℝ)^(p-N) * (B:ℝ)^N := by
          rw [← pow_add, Nat.sub_add_cancel h.le]
        rw [hpw]
        field_simp
        ring
      refine ⟨g - (t : ℤ), ?_⟩
      rw [hr, hstep, ← hg, Int.cast_sub, Int.cast_natCast, ht']
      ring

/-- A budget is feasible if a single product with this common output
denominator meets the physical error constraint after a divisible correction. -/
def CyclicFeasible (N m d : ℕ) (ε : ℝ) : Prop :=
  0 < d ∧ ∃ (a b c : Fin N → ℝ) (A G : Fin N → Fin N → Fin N → ℤ)
    (E : Fin N → Fin N → Fin N → ℝ),
    (∀ i j k, a i * b j * c k = (A i j k : ℝ) / d) ∧
    (∀ i j k, a i * b j * c k + (m:ℝ) * G i j k + E i j k =
      if cyclicDecoder i j = k then 1 else 0) ∧
    (∑ i, ∑ j, ∑ k, E i j k ^ 2) ≤ ε^2 * (N:ℝ)^2

/-- A single outer product works simultaneously for all cyclic slices.
The common denominator is prime to the modulus, even for a composite radix. -/
theorem cyclic_product (hN : 0 < N) (hB : 2 ≤ B) (hmB : m ∣ B) {ε : ℝ}
    (hε : 1 / ((B:ℝ) - 1) ≤ ε) :
    CyclicFeasible N m (B^N - 1) ε ∧ Nat.Coprime (B^N - 1) m := by
  letI : NeZero N := ⟨hN.ne'⟩
  have hb : 1 < (B:ℝ) := by exact_mod_cast (show 1 < B from hB)
  have hpow := Nat.one_lt_pow hN.ne' (show 1 < B from hB)
  have hd : (↑(B^N - 1 : ℕ) : ℝ) = (B:ℝ)^N - 1 := by
    rw [Nat.cast_sub hpow.le, Nat.cast_pow, Nat.cast_one]
  choose G hG using fun i j k : Fin N =>
    cyclic_digit hN hB hmB (i.val + j.val + N - k.val) (by omega)
  have hfactor (i j k : Fin N) :
      (B:ℝ)^i.val * (B:ℝ)^j.val * ((B:ℝ)^(N-k.val) / ((B:ℝ)^N-1)) =
        (B:ℝ)^(i.val+j.val+N-k.val) / ((B:ℝ)^N-1) := by
    rw [← mul_div_assoc, ← pow_add, ← pow_add, Nat.add_sub_assoc k.isLt.le]
  refine ⟨⟨by omega, fun i => (B:ℝ)^i.val, fun j => (B:ℝ)^j.val,
      fun k => (B:ℝ)^(N-k.val) / ((B:ℝ)^N-1),
      fun i j k => (B:ℤ)^(i.val+j.val+N-k.val), G, cyclicError B, ?_, ?_, ?_⟩,
    cyclic_denominator_coprime hN hB hmB⟩
  · intro i j k
    rw [hfactor, hd, Int.cast_pow, Int.cast_natCast]
  · intro i j k
    simp only [hfactor, cyclicDecoder_eq_iff]
    exact hG i j k
  · apply (cyclic_energy_le hN hB).trans
    have h1 : 0 < (B:ℝ) - 1 := by linarith
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / ((B:ℝ)-1)) hε 2
    rw [div_pow, one_pow] at he
    rw [div_eq_mul_one_div, mul_comm (ε^2)]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

/-- Allow either all denominators or only those coprime to the modulus. -/
def cyclicMinimum (N m : ℕ) (ε : ℝ) (coprime : Bool) : ℕ :=
  sInf {d | CyclicFeasible N m d ε ∧ (coprime = true → Nat.Coprime d m)}

theorem cyclic_minimum_spec (hN : 0 < N) (hm : 2 ≤ m) {ε : ℝ}
    (hε : 1 / ((m:ℝ) - 1) ≤ ε) (coprime : Bool) :
    CyclicFeasible N m (cyclicMinimum N m ε coprime) ε ∧
    (coprime = true → Nat.Coprime (cyclicMinimum N m ε coprime) m) ∧
    cyclicMinimum N m ε coprime < m^N := by
  let S := {d | CyclicFeasible N m d ε ∧ (coprime = true → Nat.Coprime d m)}
  obtain ⟨hf,hc⟩ := cyclic_product hN hm (dvd_refl m) hε
  have hs : m^N - 1 ∈ S := ⟨hf, fun _ => hc⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨_, hs⟩
  have hlt : m^N - 1 < m^N := by
    have := Nat.one_lt_pow hN.ne' (show 1 < m from hm)
    omega
  exact ⟨hmem.1, hmem.2, lt_of_le_of_lt (Nat.sInf_le hs) hlt⟩

theorem cyclic_minimum_le {d : ℕ} {ε : ℝ} {coprime : Bool}
    (hf : CyclicFeasible N m d ε) (hc : coprime = true → Nat.Coprime d m) :
    cyclicMinimum N m ε coprime ≤ d :=
  Nat.sInf_le (s := {d | CyclicFeasible N m d ε ∧ (coprime = true → Nat.Coprime d m)})
    ⟨hf, hc⟩

/-- Finite sandwich for the least cost. Neither direction of the lower
estimate assumes coprimality. -/
theorem cyclic_precision_sandwich (hN : 0 < N) (hm : 2 ≤ m) {ε : ℝ}
    (hε : 1 / ((m:ℝ) - 1) ≤ ε) (hu : ε ≤ 1/3) (coprime : Bool) :
    (1 - ε^2) * (1 - Real.log 2 / Real.log m) - 1 / (N:ℝ) ≤
      Real.log (cyclicMinimum N m ε coprime) / ((N:ℝ) * Real.log m) ∧
    Real.log (cyclicMinimum N m ε coprime) / ((N:ℝ) * Real.log m) ≤ 1 := by
  letI : NeZero N := ⟨hN.ne'⟩
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m from hm)
  have hmpos := Real.log_pos hm'
  have hNp : (0:ℝ) < N := by positivity
  have hden := mul_pos hNp hmpos
  obtain ⟨⟨hd, a,b,c,A,G,E,ha,h,hE⟩,_,hlt⟩ := cyclic_minimum_spec hN hm hε coprime
  constructor
  · have hε0 := (one_div_pos.mpr (sub_pos.mpr hm')).le.trans hε
    have hr := rank_one_precision_lower (cyclicDecoder_latin N) hm hd a b c A G E ha
      (fun i j k => by
        rw [h i j k]
        by_cases hijk : cyclicDecoder i j = k <;> simp [hijk])
      hε0 (by linarith) (by simpa only [Fintype.card_fin] using hE)
    rw [Fintype.card_fin] at hr
    have hs : 0 < 1 - ε^2 := by nlinarith
    have hsqrt := Real.sqrt_pos.mpr hs
    have ht : ε ≤ Real.sqrt (1 - ε^2) :=
      (Real.le_sqrt hε0 hs.le).mpr (by nlinarith)
    have hl : Real.log (1 + ε / Real.sqrt (1 - ε^2)) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith [div_le_one_of_le₀ ht hsqrt.le])
    have hc := mul_le_mul_of_nonneg_left hl (mul_pos hs hNp).le
    rw [le_div_iff₀ hden]
    have hsimp : ((1 - ε^2) * (1 - Real.log 2 / Real.log m) - 1 / (N:ℝ)) *
        ((N:ℝ) * Real.log m) =
        ((1 - ε^2) * N - 1) * Real.log m - (1 - ε^2) * N * Real.log 2 := by
      field_simp
      ring
    rw [hsimp]
    linarith only [hr, hc]
  · rw [div_le_iff₀ hden, one_mul, ← Real.log_pow, ← Nat.cast_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)

open Filter Topology

/-- Sharp first-order precision along arbitrary simultaneous growth of
the cycle and modulus. This includes vanishing tolerances strictly
larger than the error guaranteed by the geometric construction. -/
theorem cyclic_precision_limit (N m : ℕ → ℕ) (ε : ℕ → ℝ)
    (hN : Tendsto N atTop atTop) (hm : Tendsto m atTop atTop)
    (hε : Tendsto ε atTop (𝓝 0))
    (hl : ∀ᶠ t in atTop, 1 / ((m t:ℝ) - 1) ≤ ε t) (coprime : Bool) :
    Tendsto (fun t => Real.log (cyclicMinimum (N t) (m t) (ε t) coprime) /
        ((N t:ℝ) * Real.log (m t))) atTop (𝓝 1) := by
  have hNc : Tendsto (fun t => (N t:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hmc : Tendsto (fun t => (m t:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hlog := (Real.tendsto_log_atTop.comp hmc).const_div_atTop (Real.log 2)
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlow : Tendsto (fun t => (1 - ε t^2) * (1 - Real.log 2 / Real.log (m t)) -
      1 / (N t:ℝ)) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one] using
      (((h1.sub (hε.pow 2)).mul (h1.sub hlog)).sub (hNc.const_div_atTop 1))
  have hs := (hN.eventually_ge_atTop 1).and ((hm.eventually_ge_atTop 2).and
    (hl.and (hε.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h1 ?_ ?_
  · filter_upwards [hs] with t ht
    exact (cyclic_precision_sandwich ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.le coprime).1
  · filter_upwards [hs] with t ht
    exact (cyclic_precision_sandwich ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.le coprime).2

/-- In particular, the precision law holds at relative error 1/(m−1). -/
theorem cyclic_precision_threshold (N m : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hm : Tendsto m atTop atTop) (coprime : Bool) :
    Tendsto (fun t => Real.log (cyclicMinimum (N t) (m t) (1 / ((m t:ℝ)-1)) coprime) /
        ((N t:ℝ) * Real.log (m t))) atTop (𝓝 1) := by
  have hmc : Tendsto (fun t => (m t:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hsub : Tendsto (fun t => (m t:ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) hmc
  exact cyclic_precision_limit N m _ hN hm (hsub.const_div_atTop 1)
    (Eventually.of_forall fun _ => le_rfl) coprime

end
end TongWorld.ArithmeticCuts
