import TongWorld.MultiExponent

/-! # Rational denominator exponents from a family of integer parameters -/

namespace TongWorld.ArithmeticCuts

open Filter Topology

/-- The least positive parameter meeting the precision target overshoots
the threshold by a factor of at most two in the parameter. -/
private theorem multi_growth_parameter {q : ℕ} {B ε : ℝ}
    (hq : 0 < q) (hB : 1 ≤ B) (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ t : ℕ, 1 ≤ t ∧ B/(t:ℝ)^q ≤ ε ∧ (t:ℝ)^q * ε ≤ 2^q * B := by
  have hB' : 0 < B := one_pos.trans_le hB
  have hex : ∃ t : ℕ, B ≤ (t:ℝ)^q * ε := by
    obtain ⟨t,ht⟩ := exists_nat_gt (B/ε)
    have ht' : 0 < t := Nat.cast_pos.mp ((div_pos hB' he).trans ht)
    exact ⟨t,(div_le_iff₀ he).mp (ht.le.trans (le_self_pow₀ (by exact_mod_cast ht') hq.ne'))⟩
  let t := Nat.find hex
  have hl : B ≤ (t:ℝ)^q * ε := Nat.find_spec hex
  have ht : 1 ≤ t := by
    by_contra! h
    rw [show t = 0 by omega,Nat.cast_zero,zero_pow hq.ne',zero_mul] at hl
    exact not_le_of_gt hB' hl
  refine ⟨t,ht,(div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]),?_⟩
  by_cases ht1 : t = 1
  · rw [ht1,Nat.cast_one,one_pow,one_mul]
    exact (hu.trans hB).trans (le_mul_of_one_le_left hB'.le (one_le_pow₀ (by norm_num)))
  have hprev : ((t-1:ℕ):ℝ)^q * ε < B :=
    lt_of_not_ge (Nat.find_min hex (show t-1 < t by omega))
  have h2 : (t:ℝ) ≤ 2 * ((t-1:ℕ):ℝ) := by
    exact_mod_cast (show t ≤ 2*(t-1) by omega)
  calc
    _ ≤ (2 * ((t-1:ℕ):ℝ))^q * ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 q) he.le
    _ ≤ 2^q * B := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left hprev.le (by positivity)

variable {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I] {m R p q : ℕ}

/-- A power lower bound and feasible grids indexed by positive integers
give two-sided bounds at every tolerance in the unit interval. -/
theorem multi_growth_bounds (_hp : 0 < p) (hq : 0 < q)
    (hl : ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : I => i+j) m R 1 0 ε:ℝ)^q * ε^p)
    (hu : ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ d : ℕ, d ≤ C*t^p ∧ MultiFeasible (fun i j : I => i+j) m R d (B/(t:ℝ)^q)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : I => i+j) m R 1 0 ε:ℝ)^q * ε^p ∧
      (multiMinimum (fun i j : I => i+j) m R 1 0 ε:ℝ)^q * ε^p ≤ B := by
  obtain ⟨A,hA,hlo⟩ := hl
  obtain ⟨C,B,hB,hup⟩ := hu
  have hC : 0 < C := by
    obtain ⟨d,h,hf⟩ := hup 1 le_rfl
    simpa using hf.1.trans_le h
  have hB' : 0 < B := one_pos.trans_le hB
  refine ⟨A,(C:ℝ)^q * (2^q * B)^p,hA,by positivity,fun ε he hε => ⟨hlo ε he hε,?_⟩⟩
  obtain ⟨t,ht,hprec,htop⟩ := multi_growth_parameter hq hB he hε
  obtain ⟨d,hbound,hd,a,b,c,F,G,E,ha,hg,hE⟩ := hup t ht
  have hf : MultiFeasible (fun i j : I => i+j) m R d ε := by
    refine ⟨hd,a,b,c,F,G,E,ha,hg,hE.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hprec 2) (by positivity)
  have hmin : multiMinimum (fun i j : I => i+j) m R 1 0 ε ≤ d :=
    Nat.sInf_le (s := {u | MultiFeasible (fun i j : I => i+j) m R u ε ∧ u ≡ 0 [MOD 1]})
      ⟨hf,Nat.modEq_one⟩
  calc
    _ ≤ ((C:ℝ)*(t:ℝ)^p)^q * ε^p := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmin.trans hbound) q
    _ = (C:ℝ)^q * ((t:ℝ)^q * ε)^p := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm p q,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htop p) (by positivity)

/-- The exponent for the unrestricted minimum is the ratio of the
denominator and precision powers of the feasible family. -/
theorem multi_growth_limit (hp : 0 < p) (hq : 0 < q)
    (hl : ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : I => i+j) m R 1 0 ε:ℝ)^q * ε^p)
    (hu : ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ d : ℕ, d ≤ C*t^p ∧ MultiFeasible (fun i j : I => i+j) m R d (B/(t:ℝ)^q)) :
    Tendsto (fun ε : ℝ => Real.log (multiMinimum (fun i j : I => i+j) m R 1 0 ε:ℝ) /
      Real.log ε⁻¹) (𝓝[>] 0) (𝓝 ((p:ℝ)/q)) := by
  obtain ⟨A,B,hA,hB,h⟩ := multi_growth_bounds hp hq hl hu
  have hlim := denominator_exponent
    (D := fun ε => multiMinimum (fun i j : I => i+j) m R 1 0 ε ^ q) (k := p)
    hA hB (fun ε he hε => by simpa only [Nat.cast_pow] using h ε he (by linarith))
  refine (hlim.div_const (q:ℝ)).congr' (Eventually.of_forall fun ε => ?_)
  dsimp only
  rw [Nat.cast_pow,Real.log_pow,div_right_comm,mul_div_cancel_left₀ _ (by positivity)]

end TongWorld.ArithmeticCuts
