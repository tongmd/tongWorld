import TongWorld.FixedCyclicBounds

/-! # Exact two-unit binary cost with either sign of the radix -/

namespace TongWorld.ArithmeticCuts

variable {m d : ℕ} {ε : ℝ}

private theorem binary_base
    (hmod : (m:ℤ) ∣ (d:ℤ)-2 ∨ (m:ℤ) ∣ (d:ℤ)+2) :
    ∃ B s u : ℤ, s^2 = 1 ∧ (B+1)*s = d ∧ B-1 = (m:ℤ)*u := by
  rcases hmod with ⟨u,hu⟩|⟨u,hu⟩
  · exact ⟨(d:ℤ)-1,1,u,by norm_num,by ring,by linarith only [hu]⟩
  exact ⟨-(d:ℤ)-1,-1,-u,by norm_num,by ring,by linarith only [hu]⟩

private theorem binary_digit {B s u : ℤ} (hd : (B+1)*s = d) (hm : B-1 = (m:ℤ)*u)
    (p : ℕ) (hp : p ≤ 3) :
    ∃ g : ℤ, B^p*s + (m:ℤ)*d*g + (if p%2 = 1 then s else -s) =
      if p%2 = 1 then (d:ℤ) else 0 := by
  have htwo : B^2*s = s + (m:ℤ)*d*u := by
    calc
      _ = s + ((B+1)*s)*(B-1) := by ring
      _ = _ := by rw [hd,hm]; ring
  interval_cases p
  · exact ⟨0,by norm_num⟩
  · exact ⟨0,by norm_num; linarith only [hd]⟩
  · exact ⟨-u,by norm_num; linarith only [htwo]⟩
  refine ⟨-(B*u),?_⟩
  norm_num
  linarith only [hd,congrArg (fun x : ℤ => B*x) htwo]

/-- Choosing a signed radix B with B+1 = ±d makes all eight absolute
entry errors equal to 1/d. -/
theorem binary_signed_upper (_hm : 2 ≤ m) (hd : 0 < d)
    (hmod : (m:ℤ) ∣ (d:ℤ)-2 ∨ (m:ℤ) ∣ (d:ℤ)+2)
    (herr : (2:ℝ) ≤ (d:ℝ)^2 * ε^2) : CyclicFeasible 2 m d ε := by
  obtain ⟨B,s,u,hs,hB,hu⟩ := binary_base hmod
  let p (i j k : Fin 2) := i.val+j.val+(1-k.val)
  have hdec : ∀ i j k, cyclicDecoder i j = k ↔ p i j k % 2 = 1 := by decide
  choose G hG using fun i j k => binary_digit hB hu (p i j k) (by unfold p; omega)
  let E (i j k : Fin 2) := (if p i j k % 2 = 1 then (s:ℝ) else -(s:ℝ)) / d
  have hprod (i j k : Fin 2) :
      (B:ℝ)^i.val * (B:ℝ)^j.val * ((B:ℝ)^(1-k.val)*s/d) =
      (B:ℝ)^(p i j k)*s/d := by
    rw [← mul_div_assoc,← mul_assoc,← pow_add,← pow_add]
  refine ⟨hd,fun i => (B:ℝ)^i.val,fun j => (B:ℝ)^j.val,
    fun k => (B:ℝ)^(1-k.val)*s/d,fun i j k => B^(p i j k)*s,G,E,?_,?_,?_⟩
  · intro i j k
    rw [hprod,Int.cast_mul,Int.cast_pow]
  · intro i j k
    simp only [hprod,hdec]
    have h := congrArg (Int.cast : ℤ → ℝ) (hG i j k)
    simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ite,Int.cast_neg,
      Int.cast_natCast,Int.cast_zero] at h
    unfold E
    split_ifs at h ⊢ <;> field_simp <;> linarith only [h]
  · have he (i j k : Fin 2) : (E i j k)^2 = 1/(d:ℝ)^2 := by
      have hs' : (s:ℝ)^2 = 1 := by exact_mod_cast hs
      unfold E
      split <;> simp [div_pow,hs']
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [show 2*(2*(2*(1/(d:ℝ)^2))) = 8/(d:ℝ)^2 by ring,
      div_le_iff₀ (by positivity)]
    linarith only [herr]

end TongWorld.ArithmeticCuts
