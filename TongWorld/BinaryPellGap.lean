import TongWorld.BinarySpacing

/-! # Separation of near solutions of the binary Pell equation -/

namespace TongWorld.ArithmeticCuts

private theorem pell_error {a n m : ℕ} (ha : 3*n^2 ≤ 4*a^2)
    (hx : 3*(4*a^2 - 3*n^2) < 4*m^2) :
    0 ≤ 2*(a:ℝ) - Real.sqrt 3*n ∧
      (2*(a:ℝ) - Real.sqrt 3*n)*n < (m:ℝ)^2 := by
  have hsq : (Real.sqrt 3*(n:ℝ))^2 = 3*(n:ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hlo : (3:ℝ)*n^2 ≤ 4*(a:ℝ)^2 := by exact_mod_cast ha
  have hhi : (3:ℝ)*(4*(a:ℝ)^2 - 3*(n:ℝ)^2) < 4*(m:ℝ)^2 := by
    have h := Nat.cast_lt (α := ℝ) |>.mpr hx
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub ha] using h
  have hbase : 1 ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hp : 0 ≤ 2*(a:ℝ) - Real.sqrt 3*n := by
    apply sub_nonneg.mpr
    exact le_of_sq_le_sq (by linarith only [hsq,hlo]) (by positivity)
  have hlow : 2*(n:ℝ) ≤ 2*a + Real.sqrt 3*n := by
    linarith only [hp,mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg n)]
  refine ⟨hp,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hlow hp,hsq,hhi,sq_nonneg (m:ℝ)]

private theorem pell_descent {x y : ℕ} (hy : 0 < y) : x^2 ≠ 3*y^2 := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    intro he
    obtain ⟨k,rfl⟩ := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ x^2 from ⟨_,he⟩)
    have he' : y^2 = 3*k^2 := by linarith only [he]
    have hk : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      rw [this] at he'
      nlinarith
    have hlt : k < y := by
      by_contra! h
      linarith only [Nat.pow_le_pow_left h 2,he',sq_pos_of_pos hk]
    exact ih k hlt hk he'

/-- The norm of a nonzero difference is a nonzero integer. -/
private theorem pell_norm (u v : ℤ) (hv : 0 < v) :
    1 ≤ |(u:ℝ) - Real.sqrt 3*v| * |(u:ℝ) + Real.sqrt 3*v| := by
  have hne : u^2 - 3*v^2 ≠ 0 := by
    intro h
    have hs := congrArg Int.natAbs (sub_eq_zero.mp h)
    simp only [Int.natAbs_pow,Int.natAbs_mul] at hs
    exact pell_descent (Int.natAbs_pos.mpr hv.ne') hs
  rw [← abs_mul,mul_comm,← sq_sub_sq, mul_pow,Real.sq_sqrt (by norm_num)]
  exact_mod_cast Int.one_le_abs hne

/-- Two admissible denominators cannot lie in the same short relative interval. -/
theorem binary_pell_gap {a b n k m : ℕ} (hm : 2 ≤ m) (hn : 2*m^2 ≤ n) (hk : n < k)
    (ha : 3*n^2 ≤ 4*a^2) (hb : 3*k^2 ≤ 4*b^2)
    (hx : 3*(4*a^2 - 3*n^2) < 4*m^2) (hy : 3*(4*b^2 - 3*k^2) < 4*m^2) :
    n < 8*m^2*(k-n) := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨hla,hua⟩ := pell_error ha hx
  obtain ⟨hlb,hub⟩ := pell_error hb hy
  have hp : (0:ℝ) < n := by exact_mod_cast hn0
  have hn' : 2*(m:ℝ)^2 ≤ n := by exact_mod_cast hn
  have hk' : (n:ℝ) < k := by exact_mod_cast hk
  let u := 2*((b:ℤ)-a)
  let v := (k:ℤ)-n
  have hv : 0 < v := by unfold v; omega
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have he : |(u:ℝ) - Real.sqrt 3*v| * n < (m:ℝ)^2 := by
    rw [← abs_of_pos hp,← abs_mul,abs_lt]
    unfold u v
    push_cast
    constructor <;> linarith only [hua,hub,mul_nonneg hla hp.le,mul_nonneg hlb hp.le,
      mul_le_mul_of_nonneg_left hk'.le hlb]
  have hsmall : |(u:ℝ) - Real.sqrt 3*v| < 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [he,hn',hp]
  have hplus : |(u:ℝ) + Real.sqrt 3*v| ≤ 8*(v:ℝ) := by
    have hs : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hv0 : 0 ≤ (v:ℝ) := by positivity
    rw [abs_lt] at hsmall
    rw [abs_le]
    constructor <;> linarith only [hsmall.1,hsmall.2,hv',
      mul_le_mul_of_nonneg_right hs hv0,mul_nonneg (Real.sqrt_nonneg 3) hv0]
  have ht : (n:ℝ) < 8*(m:ℝ)^2*v := by
    linarith only [mul_le_mul_of_nonneg_right (pell_norm u v hv) hp.le,
      mul_le_mul_of_nonneg_left hplus (mul_nonneg (abs_nonneg ((u:ℝ) - Real.sqrt 3*v)) hp.le),
      mul_lt_mul_of_pos_right he (show 0 < (v:ℝ) by positivity)]
  have hvn : v = ((k-n:ℕ):ℤ) := by unfold v; omega
  rw [hvn] at ht
  exact_mod_cast ht

end TongWorld.ArithmeticCuts
