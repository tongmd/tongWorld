import TongWorld.CycleCRT

/-! # Universal upper bounds from periods on the seven-element cycle -/

namespace TongWorld.ArithmeticCuts

private def periodBase (k : ℕ) : ℤ := 7*cycleSpike 7 k - 1

private theorem period_next (k : ℕ) : periodBase (k+7) = periodBase k := by
  simp only [periodBase,cycleSpike,Nat.cast_add,ZMod.natCast_self,add_zero]

private theorem period_sum (k : ℕ) : periodBase k + periodBase (k+1) + periodBase (k+2) +
    periodBase (k+3) + periodBase (k+4) + periodBase (k+5) + periodBase (k+6) = 0 := by
  have hx : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by decide
  simp only [periodBase,cycleSpike,Nat.cast_add]
  rcases hx (k:ZMod 7) with h|h|h|h|h|h|h <;> simp +decide [h]

/-- A period polynomial in the shift gives an affine error numerator
f = s − T w. Modulo 7m the full numerator is identically one, while
modulo D it is −f. Thus both recurrences can use the same order. -/
private theorem period_growth {m R : ℕ} (hm : 2 ≤ m) (hR : 0 < R) (q : ℕ)
    (w : ℕ → ℤ)
    (h : ∀ T : ℕ, 14 ≤ T → ∃ D : ℕ, T^(q+1) ≤ 7*D ∧ D ≤ 7*T^(q+1) ∧
      ((T:ℤ) ∣ (D:ℤ)-1) ∧ ∃ c : Fin R → ℤ,
        let f := fun k => periodBase k - (T:ℤ)*w k
        ∀ k, (D:ℤ) ∣ f (k+R) - ∑ i, c i * f (k+i.val)) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^(q+1) ∧
      MultiFeasible (fun i j : ZMod 7 => i+j) m R d (B/(t:ℝ)^q) := by
  let u := 7*m
  let A := fun (i : Fin 2) (k : ℕ) => if i=0 then periodBase k else -(u:ℤ)*w k
  refine ⟨49*u^(q+1),cycle_growth hm hR q 1 A _ ?_⟩
  intro t ht
  let T := u*t
  have hu : 14 ≤ u := by unfold u; omega
  have hT : 14 ≤ T := hu.trans (Nat.le_mul_of_pos_right _ ht)
  obtain ⟨D,hlo,hhi,hD,c,hc⟩ := h T hT
  have hLo : t^(q+1) ≤ 7*D := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left t
    (show 0 < u by omega)) _).trans hlo
  have hHi : 7*D ≤ 49*u^(q+1)*t^(q+1) := by
    apply (Nat.mul_le_mul_left 7 hhi).trans_eq
    unfold T
    rw [mul_pow]
    ring
  let f := fun k => periodBase k - (T:ℤ)*w k
  let F := fun k => (↑(7*D:ℕ):ℤ)*cycleSpike 7 k - f k
  have hU : (u:ℤ) ∣ (D:ℤ)-1 := dvd_trans
    (by exact_mod_cast (show u ∣ T from dvd_mul_right _ _)) hD
  have hDu : (D:ZMod u) = 1 := by
    simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_one,sub_eq_zero] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hU
  have hcop : Nat.Coprime u D := by
    apply Nat.Coprime.symm
    rw [← ZMod.isUnit_iff_coprime,hDu]
    exact isUnit_one
  have hFu (k : ℕ) : (F k:ZMod u) = 1 := by
    have hTu := (ZMod.natCast_zmod_eq_zero_iff_dvd T u).mpr (dvd_mul_right _ _)
    unfold F f periodBase
    push_cast
    rw [hDu,hTu]
    ring
  have hFd (k : ℕ) : (F k:ZMod D) = -(f k:ZMod D) := by
    unfold F
    push_cast
    simp
  have hrec : ∃ r : Fin R → ℤ, ∀ k, F (k+R) ≡ ∑ i, r i * F (k+i.val)
      [ZMOD ((u*D:ℕ):ℤ)] := by
    apply cycle_crt hcop
    · let z : Fin R := ⟨0,hR⟩
      refine ⟨fun i => if i=z then 1 else 0, fun k => ?_⟩
      rw [← ZMod.intCast_eq_intCast_iff]
      simp [ite_mul,hFu]
    · refine ⟨c,fun k => ?_⟩
      have hk : (↑(f (k+R) - ∑ i, c i * f (k+i.val)) : ZMod D) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc k)
      rw [Int.cast_sub,sub_eq_zero,Int.cast_sum] at hk
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_sum,Int.cast_mul,hFd,mul_neg,Finset.sum_neg_distrib]
      simpa only [Int.cast_mul] using congrArg Neg.neg hk
  refine ⟨7*D,hLo,hHi,?_⟩
  have hE (k : ℕ) : (∑ i : Fin (1+1), (t:ℤ)^i.val*A i k) = f k := by
    rw [Fin.sum_univ_two]
    simp only [A,Fin.val_zero,Fin.val_one,pow_zero,pow_one,if_true,
      one_ne_zero,if_false,f,T,Nat.cast_mul]
    ring
  simp only [hE,show m*(7*D)=u*D by unfold u; ring]
  exact hrec

/-- The quadratic period S+S²+S⁴ on the zero-sum sequence gives
a cubic annihilator modulo 1+T+2T². -/
theorem seven_three_periods {m : ℕ} (hm : 2 ≤ m) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^2 ∧
      MultiFeasible (fun i j : ZMod 7 => i+j) m 3 d (B/(t:ℝ)^1) := by
  let w := fun k => periodBase (k+1) + periodBase (k+2) + periodBase (k+4)
  apply period_growth hm (by decide : 0 < 3) 1 w
  intro T hT
  let D := 1+T+2*T^2
  have hl : T^2 ≤ 7*D := by unfold D; omega
  have hu : D ≤ 7*T^2 := by
    have := Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 1 ≤ 2)
    rw [pow_one] at this
    unfold D
    omega
  refine ⟨D,hl,hu,?_,![1,1+2*(T:ℤ),2*T],?_⟩
  · refine ⟨1+2*(T:ℤ),?_⟩
    unfold D
    push_cast
    ring
  · intro f k
    refine ⟨periodBase (k+3) - periodBase (k+1) - periodBase k,?_⟩
    rw [Fin.sum_univ_three]
    change f (k+3) - (1*f k + (1+2*(T:ℤ))*f (k+1) + (2*(T:ℤ))*f (k+2)) = _
    simp only [f,w,D,Nat.add_assoc,Nat.reduceAdd,period_next]
    push_cast
    linear_combination 2*(T:ℤ)^2 * period_sum k

/-- For y=S+S⁻¹ the numerator is (1+Ty)s. Applying
S²(y²+(T²−2T)y−T) leaves (1−T−2T²+T³) S² y² s. -/
theorem seven_four_periods {m : ℕ} (hm : 2 ≤ m) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^3 ∧
      MultiFeasible (fun i j : ZMod 7 => i+j) m 4 d (B/(t:ℝ)^2) := by
  let w := fun k => -periodBase (k+1) - periodBase (k+6)
  apply period_growth hm (by decide : 0 < 4) 2 w
  intro T hT
  let D := T^3+1-(T+2*T^2)
  have ht₂ : T ≤ T^2 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 1 ≤ 2)
  have ht₃ : 14*T^2 ≤ T^3 := by
    rw [pow_succ T 2, mul_comm (T^2)]
    exact Nat.mul_le_mul_right _ hT
  have hl : T^3 ≤ 7*D := by unfold D; omega
  have hu : D ≤ 7*T^3 := by unfold D; omega
  have hD : (D:ℤ) = (T:ℤ)^3 + 1 - (T + 2*(T:ℤ)^2) := by
    unfold D
    rw [Nat.cast_sub (by omega : T+2*T^2 ≤ T^3+1)]
    push_cast
    rfl
  let A := (T:ℤ)^2-2*T
  refine ⟨D,hl,hu,?_,![-1,-A,(T:ℤ)-2,-A],?_⟩
  · refine ⟨(T:ℤ)^2-2*T-1,?_⟩
    rw [hD]
    ring
  · intro f k
    refine ⟨periodBase (k+4) + 2*periodBase (k+2) + periodBase k,?_⟩
    rw [Fin.sum_univ_four]
    change f (k+4) - (-1*f k + -A*f (k+1) + ((T:ℤ)-2)*f (k+2) + -A*f (k+3)) = _
    simp only [f,w,A,hD,Nat.add_assoc,Nat.reduceAdd,period_next]
    linear_combination (T:ℤ) * period_sum k

/-- For the full cyclotomic period, the recurrence coefficients are
the partial sums T+⋯+Tⁱ. Applying it to s−TSs leaves D S⁵s. -/
theorem seven_five_periods {m : ℕ} (hm : 2 ≤ m) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^6 ∧
      MultiFeasible (fun i j : ZMod 7 => i+j) m 5 d (B/(t:ℝ)^5) := by
  let w := fun k => periodBase (k+1)
  apply period_growth hm (by decide : 0 < 5) 5 w
  intro T hT
  let D := 1+T+T^2+T^3+T^4+T^5+T^6
  have hl : T^6 ≤ 7*D := by unfold D; omega
  have hu : D ≤ 7*T^6 := by
    have hp (i : ℕ) (hi : i ≤ 6) := Nat.pow_le_pow_right (by omega : 0 < T) hi
    have h₀ := hp 0 (by decide)
    have h₁ := hp 1 (by decide)
    rw [pow_zero] at h₀
    rw [pow_one] at h₁
    unfold D
    linarith only [h₀,h₁,hp 2 (by decide),hp 3 (by decide),hp 4 (by decide),hp 5 (by decide)]
  let x := (T:ℤ)
  let b := x+x^2
  let c := b+x^3
  let d := c+x^4
  let e := d+x^5
  refine ⟨D,hl,hu,?_,![x,b,c,d,e],?_⟩
  · refine ⟨1+e,?_⟩
    unfold D e d c b x
    push_cast
    ring
  · intro f k
    refine ⟨periodBase (k+5),?_⟩
    rw [Fin.sum_univ_succ,Fin.sum_univ_four]
    change f (k+5) - (x*f k + (b*f (k+1) + c*f (k+2) + d*f (k+3) + e*f (k+4))) = _
    simp only [f,w,e,d,c,b,x,D,Nat.add_assoc,Nat.reduceAdd]
    push_cast
    linear_combination -(T:ℤ) * period_sum k

end TongWorld.ArithmeticCuts
