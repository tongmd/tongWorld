import TongWorld.BlockGap
import TongWorld.BlockUpper
import TongWorld.SeedPrime
import TongWorld.WindowRecords

/-! # Transfer of the full denominator exponent to larger correction moduli -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {n p e R m M r : ℕ} [NeZero n]

/-- Every grid clearing a sum modulo a multiple of p also works modulo p. -/
theorem multi_minimum_mono (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    (hr : 0 < R) (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M) (r : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    multiMinimum (fun i j : I => i+j) p R M r ε ≤
      multiMinimum (fun i j : I => i+j) m R M r ε := by
  obtain ⟨hf,hc⟩ := multi_minimum_spec I hr hm hM r he
  exact Nat.sInf_le (s := {d | MultiFeasible (fun i j : I => i+j) p R d ε ∧
    d ≡ r [MOD M]}) ⟨multi_reduce_modulus hd hf,hc⟩

/-- A bounded change in the grid transfers the lower bound. The full-period
construction gives the upper bound for every correction modulus. -/
private theorem full_of_comparison {K s C : ℕ} (hr : 0 < R) (hR : R < n)
    (hm : 2 ≤ m) (hM : 0 < M) (hg : ClassGrowth n p R K s n) (hc : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → multiMinimum (fun i j : ZMod n => i+j) p R K s ε ≤
      multiMinimum (fun i j : ZMod n => i+j) m R M r ε * C) :
    ClassGrowth n m R M r n := by
  obtain ⟨A,_,hA,_,hlo⟩ := hg.1
  obtain ⟨B,hB,hhi⟩ := block_class_upper hm hr hR hM r
  let D := multiMinimum (fun i j : ZMod n => i+j) m R M r
  have ha : 0 < A/(C:ℝ)^R := by positivity
  have hb (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1) :
      A/(C:ℝ)^R ≤ (D ε:ℝ)^R * ε^n ∧ (D ε:ℝ)^R * ε^n ≤ B := by
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,hhi ε he hu⟩
    have hh : (multiMinimum (fun i j : ZMod n => i+j) p R K s ε : ℝ) ≤ (D ε:ℝ)*C := by
      exact_mod_cast h ε he
    rw [mul_right_comm, ← mul_pow]
    exact (hlo ε he hu).1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hh R) (by positivity))
  refine ⟨⟨_,_,ha,hB,hb⟩,?_⟩
  have ht := denominator_exponent (D := fun ε => D ε ^ R) (k := n) ha hB
    (fun ε he hu => by simpa only [Nat.cast_pow] using hb ε he (by linarith))
  refine (ht.div_const (R:ℝ)).congr' (Eventually.of_forall fun ε => ?_)
  dsimp only
  rw [Nat.cast_pow,Real.log_pow,div_right_comm,mul_div_cancel_left₀ _ (by positivity)]

/-- At the full exponent the same progression works for every multiple
of the original correction modulus, with no primality assumption. -/
theorem full_class_transfer (hr : 0 < R) (hR : R < n) (hm : 2 ≤ m) (hd : p ∣ m)
    (hM : 0 < M) (hg : ClassGrowth n p R M r n) : ClassGrowth n m R M r n := by
  refine full_of_comparison hr hR hm hM hg Nat.one_pos fun ε he => ?_
  rw [mul_one]
  exact multi_minimum_mono (ZMod n) hr hm hd hM r he

/-- It suffices to know the exponent in the single progression 1 modulo p.
A p-unit denominator has a multiple in that progression at most p times as large. -/
theorem full_unit_transfer (hp : p.Prime) (hr : 0 < R) (hR : R < n)
    (hg : ClassGrowth n p R p 1 n) (hm : 2 ≤ m) (hd : p ∣ m)
    (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n m R M r n := by
  refine full_of_comparison hr hR hm hM hg hp.pos fun ε he => ?_
  obtain ⟨hf,hc⟩ := multi_minimum_spec (ZMod n) hr hm hM r he
  have hcop := (hp.coprime_iff_not_dvd.mpr (mt (hc.dvd_iff hL).mp hu)).symm
  obtain ⟨t,ht,hres,hle⟩ := multi_class_lift hp.pos (multi_reduce_modulus hd hf)
    (show Nat.gcd _ p ∣ 1 by rw [hcop.gcd_eq_one])
  exact (Nat.sInf_le (s := {d | MultiFeasible (fun i j : ZMod n => i+j) p R d ε ∧
    d ≡ 1 [MOD p]}) ⟨ht,hres⟩).trans hle

/-- When n is prime, m is arbitrary. For a power of p it also suffices
that p occur at most once in either m or the progression modulus M. -/
theorem full_unit_classes (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hg : ClassGrowth n p R p 1 n) (hm : 2 ≤ m) (hM : 0 < M) (r : ℕ)
    (hs : n = p ∨ ¬ p^2 ∣ m ∨ ¬ p^2 ∣ M) :
    ClassGrowth n m R M r (if p ∣ m ∧ p ∣ M ∧ ¬ p ∣ r then n else cycleLevel n m R) := by
  split_ifs with h
  · exact full_unit_transfer hp hr hR hg hm h.1 hM h.2.1 h.2.2
  rcases hs with rfl|hs|hs
  · exact seed_prime_order hp hm hr hR hM h
  · exact seed_primary_growth hp hn hm hs hr hR hM h
  apply residue_class_growth hm hr hR hM
  refine Nat.coprime_of_dvd fun q hq hd hqM => ?_
  have hqn := hd.trans (Nat.gcd_dvd_left n m)
  rw [hn] at hqn
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqn)
  subst q
  have hL : p ∣ M := hqM.trans ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left M r)).symm⟩
  apply h
  refine ⟨hd.trans (Nat.gcd_dvd_right n m),hL,fun hpr => hs ?_⟩
  rw [sq]
  exact (mul_dvd_mul hqM (Nat.dvd_gcd hL hpr)).trans
    (dvd_of_eq (Nat.div_mul_cancel (Nat.gcd_dvd_left M r)))

/-- The free degree is at most n−1, giving strict separation at every
multiple of p, including repeated powers. -/
theorem full_unit_gap (hp : p.Prime) (hr : 0 < R) (hR : R < n)
    (hg : ClassGrowth n p R p 1 n) (hm : 2 ≤ m) (hd : p ∣ m)
    (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) m R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε:ℝ)) (𝓝[>] 0) atTop := by
  obtain ⟨A,_,ha,_,hD⟩ := (full_unit_transfer hp hr hR hg hm hd hM hL hu).1
  obtain ⟨_,B,_,hb,hU⟩ := (cycle_rank_growth hm hr hR).1
  have hl := (cycle_level_spec hm hr hR).2.2
  exact block_ratio hr (show cycleLevel n m R < n by omega) ha hb
    (fun ε he hle => ⟨(multi_minimum_spec (ZMod n) hr hm Nat.one_pos 0 he).1.1,
      (hU ε he hle).2⟩) (fun ε he hle => (hD ε he hle).1)

theorem full_unit_forced (hp : p.Prime) (hr : 0 < R) (hR : R < n)
    (hg : ClassGrowth n p R p 1 n) (hm : 2 ≤ m) (hd : p ∣ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε :=
  block_force_of_gap hp hm hr (fun _ hj => full_unit_gap hp hr hR hg hm hd hp.pos dvd_rfl hj)

section Records
variable {I : Type*} [Fintype I] [DecidableEq I] {H : Type*} [Group H] [MulAction H I]

/-- All correction moduli and all classes on a prime number of endpoints. -/
theorem record_full_unit_classes (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
    (hI : Fintype.card I = n) (hn : n.Prime) (hr : 0 < R) (hR : R < n)
    (hg : ClassGrowth n n R n 1 n) (hm : 2 ≤ m) (hM : 0 < M) (r : ℕ) :
    let L := if n ∣ m ∧ n ∣ M ∧ ¬ n ∣ r then n else cycleLevel n m R
    let U := multiMinimum D m R M r
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (U ε:ℝ)^R * ε^L ∧ (U ε:ℝ)^R * ε^L ≤ B) ∧
    Tendsto (fun ε : ℝ => Real.log (U ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 ((L:ℝ)/R)) := by
  rw [record_prime_minimum o D ht hD hI hn]
  exact full_unit_classes hn (pow_one n).symm hr hR hg hm hM r (.inl rfl)

theorem record_full_unit_forced (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
    (hI : Fintype.card I = n) (hn : n.Prime) (hr : 0 < R) (hR : R < n)
    (hg : ClassGrowth n n R n 1 n) (hm : 2 ≤ m) (hd : n ∣ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, n ∣ multiMinimum D m R 1 0 ε := by
  rw [record_prime_minimum o D ht hD hI hn]
  exact full_unit_forced hn hr hR hg hm hd

end Records
end TongWorld.ArithmeticCuts
