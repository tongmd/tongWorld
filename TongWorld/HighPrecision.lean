import TongWorld.CoordinateRatio
import TongWorld.LinearScale
import TongWorld.LinearWindow

/-! # Unbounded denominator ratios with logarithmically many modes -/

namespace TongWorld.ArithmeticCuts

/-- In the middle range a large precision scale places the rounded
denominator in a prescribed relative neighborhood below the modulus. -/
theorem budget_near_modulus {B p N : ℕ} {ε : ℝ} (hp : 1 < p)
    (hB : (B:ℝ) < Real.sqrt ((1:ℝ)/N)/ε)
    (hu : Real.sqrt ((1:ℝ)/N)/ε ≤ (p:ℝ)-1) :
    let a := manyBudget p 1 N ε
    B*p < (B+1)*a ∧ a < p := by
  let u := Real.sqrt ((1:ℝ)/N)/ε
  let a := manyBudget p 1 N ε
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hB
  have hpos : 0 < p := by omega
  have hle : (p:ℝ)*u/(u+1) ≤ a := by
    unfold a manyBudget
    simp only [Nat.cast_one]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hlt : (B:ℝ)*p < (B+1:ℝ)*a := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hle (by positivity))
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
    have h := mul_lt_mul_of_pos_left (show (B:ℝ) < u from hB) (by positivity : 0 < (p:ℝ))
    linarith only [h]
  refine ⟨by exact_mod_cast hlt,?_⟩
  change manyBudget p 1 N ε < p
  unfold manyBudget
  simp only [Nat.cast_one]
  suffices max 1 ⌈(p:ℝ)*u/(u+1)⌉₊ ≤ p-1 by
    exact this.trans_lt (Nat.sub_lt hpos (by decide))
  refine max_le (by omega) (Nat.ceil_le.mpr ?_)
  rw [Nat.cast_sub hpos,Nat.cast_one]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [show u ≤ (p:ℝ)-1 from hu]

/-- One prime, one mode denominator and one tolerance work simultaneously
for every mode count from twice the binary logarithm (rounded down) plus
one to d. The precision relative to the rank deficiency can be forced
arbitrarily high throughout this nonempty interval. -/
theorem high_precision_ratio (M B : ℕ) :
    ∃ p d : ℕ, Nat.Prime p ∧ B < d ∧ 20 ≤ d ∧ 2*d ≤ p ∧ (p:ℤ) ∣ (d:ℤ)^2+1 ∧
      2*Nat.log 2 p+1 ≤ d ∧ 0 < rootTolerance d ∧ (B:ℝ)*rootTolerance d < 1 ∧
      ∀ K : ℕ, 2*Nat.log 2 p+1 ≤ K → K ≤ d →
        let T := coordinateTensor K
        let ε := rootTolerance d
        let a := manyBudget p 1 (3*K) ε
        let R := 3*K-1
        let u := Real.sqrt ((1:ℝ)/(3*K:ℕ))/ε
        3 ≤ K ∧ u^2 = (d:ℝ)^2/(2*K) ∧ (B:ℝ) < u ∧ M*d < a ∧ p/2 < a ∧
          B*p < (B+1)*a ∧ a < p ∧
          ∀ restrict : Bool,
            tensorMinimum T (coordinateConstraints K R) p ε restrict = d ∧
            tensorMinimum T (CPBound R) p ε restrict = a ∧
            tensorMinimum T (EveryCut R) p ε restrict = a := by
  let N := 2*B^2+B+20
  obtain ⟨p,d,hp,hN,hd,hroot,hhalf,hbig,hε⟩ := ratio_parameters M N
  have hd20 : 20 ≤ d := by unfold N at hN; omega
  have hBN : B ≤ N := by unfold N; omega
  have he : 0 < rootTolerance d := by unfold rootTolerance; positivity
  have hε' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hBN) he.le).trans_lt hε
  refine ⟨p,d,hp,hBN.trans_lt hN,hd20,hhalf,hroot,log_window_le hp.pos hd20 hroot,he,hε',
    fun K hlo hhi => ?_⟩
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^1 ≤ p)
  have hk : 3 ≤ K := by omega
  have hks := (Nat.mul_le_mul_left 2 hhi).trans_lt (linear_window hd20 hroot).1
  obtain ⟨hsq,hu⟩ := small_window_scale (by omega : 0 < K) hhi
    (by unfold N at hN; omega : 2*B^2 < d)
  have h := coordinate_window_gap hp hd hhalf hroot hk hks (log_window hp.pos hlo)
  have ha := (h false).2.2.1
  have hub := (root_scale hd (by omega : 0 < K) hks hhalf).2.2.2.1
  have hnear := budget_near_modulus hp.one_lt hu hub
  exact ⟨hk,hsq,hu,hbig.trans_lt ha,ha,hnear.1,hnear.2,fun r => ⟨(h r).2.1,(h r).2.2.2⟩⟩

end TongWorld.ArithmeticCuts
