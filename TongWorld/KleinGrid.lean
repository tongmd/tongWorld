import TongWorld.FourLift
import TongWorld.KleinCharacters

/-! # An integral product for the Klein addition table at odd modulus -/

namespace TongWorld.ArithmeticCuts

/-- Each nontrivial character costs at most one sixth of the tolerance. -/
private theorem klein_error_bound {p q r T c ε x y z : ℝ} (ht : 0 < T)
    (hp : T ≤ p) (hq : T ≤ q) (hr : T ≤ r)
    (hc : 0 ≤ c) (he : 0 < ε) (hb : 6*c ≤ T*ε)
    (hx : |x| = 1) (hy : |y| = 1) (hz : |z| = 1) :
    |c*(q*r*x + p*r*y + p*q*z)/(p*q*r)| ≤ ε/2 := by
  have h₁ := ht.trans_le hp
  have h₂ := ht.trans_le hq
  have h₃ := ht.trans_le hr
  have h (a b : ℝ) (ha : T ≤ a) (hb' : |b| = 1) : |c*b/a| ≤ ε/6 := by
    rw [abs_div,abs_mul,hb',mul_one,abs_of_nonneg hc,abs_of_pos (ht.trans_le ha)]
    apply (div_le_iff₀ (ht.trans_le ha)).mpr
    linarith [mul_le_mul_of_nonneg_right ha he.le]
  rw [show c*(q*r*x + p*r*y + p*q*z)/(p*q*r) = c*x/p + c*y/q + c*z/r by
    field_simp
    ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (h p x hp hx) (h q y hq hy))) (h r z hr hz)).trans_eq ?_)
  ring

/-- Lift the four character summands separately. The inverse of four
modulo m corrects the common coefficient in the orthogonality identity. -/
theorem klein_odd_grid {m T c : ℕ} {ε : ℝ} (hm : m ∣ T) (ht : Even T) (htp : 0 < T)
    (hc : (m:ℤ) ∣ (c:ℤ)*4-1) (he : 0 < ε) (hb : 6*(c:ℝ) ≤ (T:ℝ)*ε) :
    MergeFeasible (fun i j : KleinLabel => i+j) m ((T+1)*(2*T+1)*(3*T+1)) ε := by
  let p := T+1
  let q := 2*T+1
  let r := 3*T+1
  let d := p*q*r
  have hd : 0 < d := by unfold d p q r; positivity
  let X (s : Fin 4) (i j k : KleinLabel) := kleinSign s i*kleinSign s j*kleinSign s k
  let δ (i j k : KleinLabel) : ℤ := if i+j=k then 1 else 0
  let Z (i j k : KleinLabel) := (c:ℤ)*((q:ℤ)*r*X 1 i j k + (p:ℤ)*r*X 2 i j k +
    (p:ℤ)*q*X 3 i j k)
  obtain ⟨a,b,w,hw⟩ := four_lift kleinSign m T hm ht c
  obtain ⟨t,ht'⟩ := hc
  have hl (i j k : KleinLabel) : (m:ℤ)*d ∣ (d:ℤ)*δ i j k - Z i j k - a i*b j*w k := by
    obtain ⟨g,hg⟩ := hw i j k
    refine ⟨g - t*δ i j k,?_⟩
    have hx : X 0 i j k + X 1 i j k + X 2 i j k + X 3 i j k = 4*δ i j k :=
      klein_sign_sum i j k
    rw [show (T:ℤ)+1 = (p:ℤ) by simp [p],
      show 2*(T:ℤ)+1 = (q:ℤ) by simp [q],
      show 3*(T:ℤ)+1 = (r:ℤ) by simp [r]] at hg
    unfold X at hx
    simp only [d,Z,X,Nat.cast_mul]
    linear_combination hg - (c:ℤ)*p*q*r * hx - (p:ℤ)*q*r*δ i j k * ht'
  choose G hG using hl
  let E (i j k : KleinLabel) : ℝ := (Z i j k:ℝ)/d
  change MergeFeasible (fun i j : KleinLabel => i+j) m d ε
  refine ⟨hd,fun i => a i,fun j => b j,fun k => (w k:ℝ)/d,fun i j k => a i*b j*w k,
    G,E,?_,?_,?_⟩
  · intro i j k
    simp only [← mul_div_assoc,Int.cast_mul]
  · intro i j k
    have h := congrArg (Int.cast : ℤ → ℝ) (hG i j k)
    simp only [δ,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ite,
      Int.cast_one,Int.cast_zero,mul_ite,mul_one,mul_zero] at h
    unfold E
    field_simp
    linear_combination -h
  · have hX (s : Fin 4) (i j k : KleinLabel) : |(X s i j k:ℝ)| = 1 := by
      simp only [X,Int.cast_mul,abs_mul,klein_sign_abs,one_mul]
    have hE (i j k : KleinLabel) : E i j k^2 ≤ (ε/2)^2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      simp only [E,Z,d,Int.cast_mul,Int.cast_add,Int.cast_natCast,Nat.cast_mul]
      exact klein_error_bound (Nat.cast_pos.mpr htp)
        (Nat.cast_le.mpr (by unfold p; omega)) (Nat.cast_le.mpr (by unfold q; omega))
        (Nat.cast_le.mpr (by unfold r; omega)) (Nat.cast_nonneg c) he hb
        (hX 1 i j k) (hX 2 i j k) (hX 3 i j k)
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      Finset.sum_le_sum (fun k _ => hE i j k)))).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,klein_card]
    push_cast
    ring

end TongWorld.ArithmeticCuts
