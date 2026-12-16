import TongWorld.ProgressionDivisor
import TongWorld.ProgressionTest
import TongWorld.MultiTransport
import Mathlib.Data.Nat.Factorization.Basic

/-! # Comparing two denominator progressions for every rank and modulus -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {L M r s R m d : ℕ} {ε : ℝ}

theorem progression_lift {I : Type*} [Fintype I] [DecidableEq I] {D : I → I → I}
    (hL : 0 < L) (h : progressionDivisor L M s ∣ r) (hf : MultiFeasible D m R d ε)
    (hd : d ≡ s [MOD M]) :
    ∃ t, MultiFeasible D m R t ε ∧ t ≡ r [MOD L] ∧ t ≤ Nat.lcm d L := by
  have hg : Nat.gcd d L ∣ r := by
    refine Dvd.dvd.trans ((dvd_progressionDivisor hL).mpr ⟨Nat.gcd_dvd_right _ _, ?_⟩) h
    exact (hd.dvd_iff (Nat.gcd_dvd_right _ _)).mp
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  let x := Nat.chineseRemainder' hg.zero_modEq_nat
  have hx : x.val ≡ r [MOD L] := x.property.2
  by_cases hz : x.val = 0
  · rw [hz] at hx
    exact ⟨_,multi_multiple hf (Nat.lcm_pos hf.1 hL) (Nat.dvd_lcm_left _ _),
      (Nat.dvd_lcm_right _ _).modEq_zero_nat.trans hx,le_rfl⟩
  exact ⟨_,multi_multiple hf (Nat.pos_of_ne_zero hz) (Nat.modEq_zero_iff_dvd.mp x.property.1),
    hx,(Nat.chineseRemainder'_lt_lcm hg.zero_modEq_nat hf.1.ne' hL.ne').le⟩

theorem progression_compare (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    (hL : 0 < L) (hM : 0 < M) (h : progressionDivisor L M s ∣ r)
    (hm : 2 ≤ m) (hr : 0 < R) (he : 0 < ε) :
    multiMinimum (fun i j : I => i+j) m R L r ε ≤
      multiMinimum (fun i j : I => i+j) m R M s ε * L := by
  obtain ⟨hf,hc⟩ := multi_minimum_spec I hr hm hM s he
  obtain ⟨t,hf',hc',hle⟩ := progression_lift hL h hf hc
  exact le_trans (Nat.sInf_le (s := {d | MultiFeasible (fun i j : I => i+j) m R d ε ∧
    d ≡ r [MOD L]}) ⟨hf',hc'⟩) (hle.trans (Nat.le_of_dvd (Nat.mul_pos hf.1 hL)
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))))

theorem record_progression_compare {I : Type*} [Fintype I] [DecidableEq I]
    {H : Type*} [Group H] [MulAction H I] (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
    (hL : 0 < L) (hM : 0 < M) (h : progressionDivisor L M s ∣ r)
    (hm : 2 ≤ m) (hr : 0 < R) (he : 0 < ε) :
    multiMinimum D m R L r ε ≤ multiMinimum D m R M s ε * L := by
  letI := RecordMerge.recordGroup o D ht hD
  exact progression_compare I hL hM h hm hr he

/-- When the comparison fails, one explicit rank-one cyclic test detects it. -/
theorem progression_witness (hL : 0 < L) (hM : 0 < M) (h : ¬ progressionDivisor L M s ∣ r) :
    let k := progressionDivisor L M s
    2 ≤ k ∧ k ∣ L ∧
      Tendsto (fun ε : ℝ => (multiMinimum (@cyclicDecoder k) k 1 L r ε:ℝ) /
        (multiMinimum (@cyclicDecoder k) k 1 M s ε:ℝ)) (𝓝[>] 0) atTop := by
  let k := progressionDivisor L M s
  obtain ⟨hd,hg⟩ := (dvd_progressionDivisor (k:=k) (M:=M) (s:=s) hL).mp dvd_rfl
  have hk : 2 ≤ k := by
    have hp := Nat.pos_of_dvd_of_pos hd hL
    have hn : k ≠ 1 := fun he => h (he.symm ▸ one_dvd r : k ∣ r)
    omega
  exact ⟨hk,hd,progression_unbounded hL hM hk hd h hg⟩

/-- The constant may depend on the instance. A successful finite test
already gives the single uniform constant L for every instance. -/
theorem progression_compare_iff (hL : 0 < L) (hM : 0 < M) :
    progressionDivisor L M s ∣ r ↔
      ∀ (I : Type) [Fintype I] [DecidableEq I] [AddCommGroup I] (m R : ℕ),
        2 ≤ m → 0 < R → ∃ C : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
          (multiMinimum (fun i j : I => i+j) m R L r ε : ℝ) /
            (multiMinimum (fun i j : I => i+j) m R M s ε : ℝ) ≤ C := by
  constructor
  · intro h I _ _ _ m R hm hr
    refine ⟨L, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε he
    change 0 < ε at he
    have hp := (multi_minimum_spec I hr hm hM s he).1.1
    apply (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr
    rw [mul_comm]
    exact_mod_cast progression_compare I hL hM h hm hr he
  · intro hc
    by_contra h
    let k := progressionDivisor L M s
    obtain ⟨hk,_,ht⟩ := progression_witness hL hM h
    letI : NeZero k := ⟨by change 2 ≤ k at hk; omega⟩
    obtain ⟨C,hC⟩ := hc (Fin k) k 1 hk Nat.one_pos
    obtain ⟨ε,he,he'⟩ := (hC.and (ht.eventually (eventually_gt_atTop C))).exists
    exact (not_lt_of_ge he) he'

/-- Failure can always be detected at a prime power dividing the target period. -/
theorem progression_prime_test (hL : 0 < L) (hM : 0 < M) (h : ¬ progressionDivisor L M s ∣ r) :
    ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ p^a ∣ L ∧ ¬p^a ∣ r ∧ Nat.gcd (p^a) M ∣ s ∧
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
        A ≤ ((multiMinimum (@cyclicDecoder (p^a)) (p^a) 1 L r ε:ℝ) /
          (multiMinimum (@cyclicDecoder (p^a)) (p^a) 1 M s ε:ℝ))*ε ∧
        ((multiMinimum (@cyclicDecoder (p^a)) (p^a) 1 L r ε:ℝ) /
          (multiMinimum (@cyclicDecoder (p^a)) (p^a) 1 M s ε:ℝ))*ε ≤ B := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h
  push_neg at h
  obtain ⟨p,a,hp,hd,hr⟩ := h
  have ha : 0 < a := Nat.pos_of_ne_zero fun he => hr (by rw [he,pow_zero]; exact one_dvd _)
  obtain ⟨h₁,h₂⟩ := (dvd_progressionDivisor hL).mp hd
  have hk : 2 ≤ p^a := Nat.one_lt_pow ha.ne' hp.one_lt
  exact ⟨p,a,hp,ha,h₁,hr,h₂,progression_test hL hM hk h₁ hr h₂⟩

/-- The same two progressions have opposite strict order on two cyclic tables. -/
theorem progression_reversal :
    Tendsto (fun ε : ℝ => (multiMinimum (@cyclicDecoder 3) 3 1 6 2 ε:ℝ) /
      (multiMinimum (@cyclicDecoder 3) 3 1 6 3 ε:ℝ)) (𝓝[>] 0) atTop ∧
    Tendsto (fun ε : ℝ => (multiMinimum (@cyclicDecoder 2) 2 1 6 3 ε:ℝ) /
      (multiMinimum (@cyclicDecoder 2) 2 1 6 2 ε:ℝ)) (𝓝[>] 0) atTop :=
  ⟨progression_unbounded (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    progression_unbounded (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- The finite divisor test describes actual positive denominators. -/
theorem progression_divides_iff {q : ℕ} (hL : 0 < L) (hM : 0 < M) (hq : q ∣ L) :
    q ∣ progressionDivisor L M s ↔ ∃ d : ℕ, 0 < d ∧ q ∣ d ∧ d ≡ s [MOD M] := by
  rw [dvd_progressionDivisor hL, and_iff_right hq]
  constructor
  · intro hg
    let x := Nat.chineseRemainder' hg.zero_modEq_nat
    have hdiv := Nat.modEq_zero_iff_dvd.mp x.property.1
    have hm : x.val ≡ s [MOD M] := x.property.2
    by_cases hx : x.val = 0
    · rw [hx] at hm
      exact ⟨q*M,Nat.mul_pos (Nat.pos_of_dvd_of_pos hq hL) hM,dvd_mul_right _ _,
        (dvd_mul_left M q).modEq_zero_nat.trans hm⟩
    exact ⟨x.val,Nat.pos_of_ne_zero hx,hdiv,hm⟩
  · rintro ⟨d,_,hd,hs⟩
    exact (hs.dvd_iff (Nat.gcd_dvd_right _ _)).mp ((Nat.gcd_dvd_left _ _).trans hd)

end TongWorld.ArithmeticCuts
