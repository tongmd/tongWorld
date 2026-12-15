import TongWorld.RecordDenominators

/-! # Prime divisors forced at the unrestricted precision exponent -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {I H : Type*} [Fintype I] [DecidableEq I] [Group H] [MulAction H I]
    {m : ℕ} (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)

include ht hD

/-- A feasible denominator of order ε^{1-N} can keep its entire part
supported on the primes of m equal to that of the group order. -/
theorem record_factored_upper (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ q : ℕ, MergeFeasible D m (Fintype.card I*q) ε ∧ Nat.Coprime q m ∧
        ((Fintype.card I*q:ℕ):ℝ)*ε^(Fintype.card I-1) ≤ C := by
  letI := RecordMerge.recordGroup o D ht hD
  exact addition_thin_upper I hm

/-- The same threshold works simultaneously for every common prime, for
every feasible denominator obeying the stated upper bound. -/
theorem record_forced_primes (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    {C ε : ℝ} {d : ℕ} (he : 0 < ε) (hf : MergeFeasible D m d ε)
    (hb : (d:ℝ)*ε^(Fintype.card I-1) ≤ C)
    (hs : C*ε*(((m:ℝ)+1)*(Fintype.card I:ℝ)^2)^Fintype.card I < 1)
    {p : ℕ} (hp : Nat.Prime p) (hpN : p ∣ Fintype.card I) (hpm : p ∣ m) : p ∣ d := by
  by_contra hpd
  have hl := record_pencil_lower o D ht hD hp hpN hpm hpd he.le hf
  have hpm' : (p:ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hpm)
  have h1 : (d:ℝ)*ε^Fintype.card I ≤ C*ε := by
    have hx := mul_le_mul_of_nonneg_right hb he.le
    rwa [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card I)] at hx
  refine (not_le_of_gt hs) (hl.trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
  rw [mul_assoc (d:ℝ),← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (Fintype.card I:ℝ)*((1+(m:ℝ))*ε*Fintype.card I) := by gcongr
    _ = _ := by ring

/-- Every unrestricted minimizer must eventually contain all common primes. -/
theorem record_minimum_primes (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Nat.Prime p → p ∣ Fintype.card I → p ∣ m →
      p ∣ mergeMinimum D m ε false := by
  obtain ⟨_,C,_,_,hb⟩ := record_denominator_bounds o D ht hD hn hm false
  let A := (((m:ℝ)+1)*(Fintype.card I:ℝ)^2)^Fintype.card I
  have hlim : Tendsto (fun ε : ℝ => C*ε*A) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id)).const_mul C).mul_const A
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3),
    hlim.eventually (gt_mem_nhds zero_lt_one)] with ε he hs
  have hu := (hb ε he.1 he.2).2
  rw [show recordExponent (Fintype.card I) m false = Fintype.card I-1 by
    simp [recordExponent]] at hu
  exact fun _ => record_forced_primes o D ht hD hn hm he.1
    (merge_minimum_spec o D ht hD hm he.1 false).1 hu hs

/-- An arbitrary divisor of the modulus can be avoided at the smaller
exponent precisely when it is coprime to the group order. -/
theorem record_avoidance_iff (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    {s : ℕ} (hsm : s ∣ m) :
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible D m d ε ∧ Nat.Coprime d s ∧
        (d:ℝ)*ε^(Fintype.card I-1) ≤ C) ↔ Nat.Coprime (Fintype.card I) s := by
  constructor
  · rintro ⟨C,_,h⟩
    by_contra hns
    obtain ⟨p,hp,hpN,hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hns
    let A := (((m:ℝ)+1)*(Fintype.card I:ℝ)^2)^Fintype.card I
    have hlim : Tendsto (fun ε : ℝ => C*ε*A) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0:ℝ)) (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id)).const_mul C).mul_const A
    obtain ⟨ε,⟨he,hu⟩,hs⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT
      (zero_lt_one : (0:ℝ) < 1))).and (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
    obtain ⟨d,hf,hc,hb⟩ := h ε he hu
    exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hps hc.symm)
      (record_forced_primes o D ht hD hn hm he hf hb hs hp hpN (hps.trans hsm))
  intro hns
  obtain ⟨C,hC,h⟩ := record_factored_upper o D ht hD hm
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨q,hf,hc,hb⟩ := h ε he hu
  exact ⟨_,hf,Nat.coprime_mul_iff_left.mpr ⟨hns,Nat.Coprime.of_dvd_right hsm hc⟩,hb⟩

end TongWorld.ArithmeticCuts
