import TongWorld.AdditionGCD

/-! # Residues controlled by the order of a finite abelian record group -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {m L r : ℕ}

section Records
variable {I H : Type*} [Fintype I] [DecidableEq I] [Group H] [MulAction H I]
    {D : I → I → I} (o : I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)

/-- Passing to a multiple in a specified class costs at most a factor of the period. -/
theorem class_lift_bound {d k : ℕ} {ε C : ℝ} (hL : 0 < L) (he : 0 < ε)
    (hf : MergeFeasible D m d ε) (hr : Nat.gcd d L ∣ r) (hb : (d:ℝ)*ε^k ≤ C) :
    (classMinimum D m L r ε:ℝ)*ε^k ≤ C*L := by
  obtain ⟨e,hf',hr',hle⟩ := grid_class_lift hL hf hr
  have hmin : classMinimum D m L r ε ≤ e :=
    Nat.sInf_le (s := {u | MergeFeasible D m u ε ∧ u ≡ r [MOD L]}) ⟨hf',hr'⟩
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmin.trans hle))
    (by positivity)) ?_
  rw [Nat.cast_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

include ht hD

/-- Construct at modulus mL and absorb L into the integral correction.
The factor accompanying the group order is a unit modulo every divisor of mL. -/
theorem record_class_order_witness (hm : 2 ≤ m) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible D m d ε ∧ Nat.gcd d L = Nat.gcd (Fintype.card I) L ∧
        (d:ℝ)*ε^(Fintype.card I-1) ≤ C := by
  have hp : 2 ≤ m*L := hm.trans (Nat.le_mul_of_pos_right _ hL)
  obtain ⟨C,hC,h⟩ := record_factored_upper o D ht hD hp
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨q,⟨hd,a,b,c,A,G,E,ha,hg,hE⟩,hc,hb⟩ := h ε he hu
  have hq : Nat.Coprime q L := Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hc
  refine ⟨_,⟨hd,a,b,c,A,fun i j k => L*G i j k,E,ha,?_,hE⟩,
    hq.gcd_mul_right_cancel _,hb⟩
  intro i j k
  simpa only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_assoc] using hg i j k

/-- For any positive period, every class divisible by gcd(N,L)
has the unrestricted exponent. -/
theorem record_class_order_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hr : Nat.gcd (Fintype.card I) L ∣ r) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum D m L r ε:ℝ)*ε^(Fintype.card I-1) ∧
      (classMinimum D m L r ε:ℝ)*ε^(Fintype.card I-1) ≤ b := by
  obtain ⟨C,hC,h⟩ := record_class_order_witness o ht hD hm hL
  refine ⟨1/2,C*L,by norm_num,by positivity,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hg,hb⟩ := h ε he (by linarith)
  exact ⟨record_lower o D ht hD hn hm he hu (class_minimum_spec o ht hD hm hL r he).1,
    class_lift_bound hL he hf (hg.symm ▸ hr) hb⟩

theorem record_class_order_limit (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hr : Nat.gcd (Fintype.card I) L ∣ r) :
    Tendsto (fun ε : ℝ => Real.log (classMinimum D m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 ((Fintype.card I:ℝ)-1)) := by
  obtain ⟨_,_,ha,hb,h⟩ := record_class_order_bounds o ht hD hn hm hL hr
  simpa only [Nat.cast_sub (by omega : 1 ≤ Fintype.card I),Nat.cast_one] using
    denominator_exponent (D := classMinimum D m L r) ha hb h

/-- Missing a divisor common to N, m and L costs one further power
of inverse tolerance, without any assumption on the other residues. -/
theorem record_class_missing_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hr : ¬ Nat.gcd (Nat.gcd (Fintype.card I) m) L ∣ r) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum D m L r ε:ℝ)*ε^Fintype.card I ∧
      (classMinimum D m L r ε:ℝ)*ε^Fintype.card I ≤ b := by
  obtain ⟨C,hC,h⟩ := record_class_full o ht hD hm hL
  let A := (Real.sqrt (Fintype.card I))^Fintype.card I
  have hi : 0 < Fintype.card I := by omega
  have hA : 0 < A := by unfold A; positivity
  refine ⟨1/A,C*L,by positivity,by positivity,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hc,hb⟩ := h ε he (by linarith)
  refine ⟨(div_le_iff₀ hA).mpr ?_,
    class_lift_bound hL he hf (by rw [hc.gcd_eq_one]; exact one_dvd _) hb⟩
  obtain ⟨hf',hr'⟩ := class_minimum_spec o ht hD hm hL r he
  have hl := record_missing_gcd o D ht hD he hf' (fun hd =>
    hr ((hr'.dvd_iff (Nat.gcd_dvd_right _ _)).mp ((Nat.gcd_dvd_left _ _).trans hd)))
  rw [mul_pow,mul_comm ((Real.sqrt (Fintype.card I))^_),← mul_assoc] at hl
  exact hl

theorem record_class_missing_limit (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hr : ¬ Nat.gcd (Nat.gcd (Fintype.card I) m) L ∣ r) :
    Tendsto (fun ε : ℝ => Real.log (classMinimum D m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (Fintype.card I:ℝ)) := by
  obtain ⟨_,_,ha,hb,h⟩ := record_class_missing_bounds o ht hD hn hm hL hr
  exact denominator_exponent (D := classMinimum D m L r) ha hb h

/-- All residues are classified if the part of the period shared with
the group order divides the modulus. -/
theorem record_class_period_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hperiod : Nat.gcd (Fintype.card I) L ∣ m) (r : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum D m L r ε:ℝ)*ε^classExponent (Fintype.card I) m L r ∧
      (classMinimum D m L r ε:ℝ)*ε^classExponent (Fintype.card I) m L r ≤ b := by
  have hg : Nat.gcd (Nat.gcd (Fintype.card I) m) L = Nat.gcd (Fintype.card I) L := by
    rw [Nat.gcd_assoc,Nat.gcd_comm m L,← Nat.gcd_assoc,Nat.gcd_eq_left hperiod]
  have hw : ClassWitness D m L := by
    unfold ClassWitness
    rw [hg]
    exact record_class_order_witness o ht hD hm hL
  exact class_denominator_bounds o ht hD hn hm hL hw r

theorem record_class_period_limit (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hperiod : Nat.gcd (Fintype.card I) L ∣ m) (r : ℕ) :
    Tendsto (fun ε : ℝ => Real.log (classMinimum D m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (classExponent (Fintype.card I) m L r:ℝ)) := by
  obtain ⟨_,_,ha,hb,h⟩ := record_class_period_bounds o ht hD hn hm hL hperiod r
  exact denominator_exponent (D := classMinimum D m L r) ha hb h

end Records

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]

theorem addition_class_order_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hr : Nat.gcd (Fintype.card I) L ∣ r) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum (fun i j : I => i+j) m L r ε:ℝ)*ε^(Fintype.card I-1) ∧
      (classMinimum (fun i j : I => i+j) m L r ε:ℝ)*ε^(Fintype.card I-1) ≤ b :=
  record_class_order_bounds 0 (addition_reach I) (addition_exact I) hn hm hL hr

theorem addition_class_order_limit (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hr : Nat.gcd (Fintype.card I) L ∣ r) :
    Tendsto (fun ε : ℝ => Real.log (classMinimum (fun i j : I => i+j) m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 ((Fintype.card I:ℝ)-1)) :=
  record_class_order_limit 0 (addition_reach I) (addition_exact I) hn hm hL hr

theorem addition_class_missing_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hr : ¬ Nat.gcd (Nat.gcd (Fintype.card I) m) L ∣ r) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum (fun i j : I => i+j) m L r ε:ℝ)*ε^Fintype.card I ∧
      (classMinimum (fun i j : I => i+j) m L r ε:ℝ)*ε^Fintype.card I ≤ b :=
  record_class_missing_bounds 0 (addition_reach I) (addition_exact I) hn hm hL hr

theorem addition_class_missing_limit (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hr : ¬ Nat.gcd (Nat.gcd (Fintype.card I) m) L ∣ r) :
    Tendsto (fun ε : ℝ => Real.log (classMinimum (fun i j : I => i+j) m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (Fintype.card I:ℝ)) :=
  record_class_missing_limit 0 (addition_reach I) (addition_exact I) hn hm hL hr

theorem addition_class_period_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hperiod : Nat.gcd (Fintype.card I) L ∣ m) (r : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum (fun i j : I => i+j) m L r ε:ℝ)*ε^classExponent (Fintype.card I) m L r ∧
      (classMinimum (fun i j : I => i+j) m L r ε:ℝ)*ε^classExponent (Fintype.card I) m L r ≤ b :=
  record_class_period_bounds 0 (addition_reach I) (addition_exact I) hn hm hL hperiod r

theorem addition_class_period_limit (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hperiod : Nat.gcd (Fintype.card I) L ∣ m) (r : ℕ) :
    Tendsto (fun ε : ℝ => Real.log (classMinimum (fun i j : I => i+j) m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (classExponent (Fintype.card I) m L r:ℝ)) :=
  record_class_period_limit 0 (addition_reach I) (addition_exact I) hn hm hL hperiod r

end TongWorld.ArithmeticCuts
