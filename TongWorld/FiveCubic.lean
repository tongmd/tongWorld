import TongWorld.FiveCompanion

/-! # A cubic denominator for two products on five labels -/

namespace TongWorld.ArithmeticCuts

variable {m l t : ℕ}

private theorem cubic_size (hm : 2 ≤ m) (ht : 1 ≤ t) (l : ℕ) :
    let b := 5*l+3
    let T := 2*b+m*t
    ∃ d : ℕ, t^3 ≤ d ∧ d ≤ 2*(2*b+m)^3*t^3 ∧
      (d:ℤ) = (T:ℤ)^3 - (b:ℤ)*T^2 + (b:ℤ)*T - 1 := by
  intro b T
  have hT : t ≤ T := by
    unfold T
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < m)).trans (Nat.le_add_left _ _)
  have hbt : b ≤ T := by unfold T; omega
  have htop : T ≤ (2*b+m)*t := by
    unfold T
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht) _
  have hb : 1 ≤ b := by unfold b; omega
  have hprod := Nat.mul_le_mul hb (ht.trans hT)
  let d := T^2*(b+m*t)+b*T-1
  refine ⟨d,?_,?_,?_⟩
  · have hl : t^3 ≤ T^2*(b+m*t) := by
      rw [pow_succ]
      have hm' : t ≤ m*t := Nat.le_mul_of_pos_left t (by omega)
      gcongr
      omega
    unfold d
    omega
  · have h₁ : T^2*(b+m*t) ≤ T^3 := by
      rw [pow_succ T 2]
      gcongr
      unfold T
      omega
    have h₂ : b*T ≤ T^3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right T (hbt.trans (le_self_pow₀ (ht.trans hT) (by decide)))
    rw [mul_assoc,← mul_pow]
    refine le_trans (b := 2*T^3) ?_ (by gcongr)
    unfold d
    omega
  · unfold d
    rw [Nat.cast_sub (by omega : 1 ≤ T^2*(b+m*t)+b*T)]
    unfold T
    push_cast
    ring

private theorem cubic_residue (l : ℤ) (hl : (m:ℤ) ∣ 5*(5*l^2+5*l+1)) (t : ℕ)
    (T d : ℤ) (hT : T = -2*(-5*l-3) + (m:ℤ)*t)
    (hd : d = T^3 + (-5*l-3)*T^2 - (-5*l-3)*T - 1) :
    let a := -5*l-3
    (↑(T^2+a*T-a+d*l) : ZMod m) = 1 := by
  have hp := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hl
  intro a
  dsimp only [a]
  rw [hd,hT]
  push_cast at hp ⊢
  simp only [ZMod.natCast_self,zero_mul,add_zero]
  linear_combination (20*(l:ZMod m)^2 + 18*l + 4)*hp

/-- For T congruent to −2a put d = g(T), where g is the cubic
recurrence polynomial. The divided difference of g plus dl gives
a monic quadratic recurrence modulo md. -/
theorem five_cubic (hm : 2 ≤ m) (hl : (m:ℤ) ∣ 5*(5*(l:ℤ)^2 + 5*l + 1)) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^3 ∧
      MultiFeasible (fun i j : ZMod 5 => i+j) m 2 d (B/(t:ℝ)^2) := by
  let b := 5*l+3
  let a := -5*(l:ℤ)-3
  obtain ⟨s,hs,hsp⟩ := five_cube_sequence l hl
  refine ⟨2*(2*b+m)^3,five_growth hm (by decide : 0 < 2) 2 1
    (fun k => (m:ℤ)*s k) (fun k => -2*a*s k - s (k+1)) _ ?_⟩
  intro t ht
  let T : ℤ := ↑(2*b+m*t)
  obtain ⟨d,hlo,hhi,hd⟩ := cubic_size hm ht l
  have hT : T = -2*a + (m:ℤ)*t := by unfold T a b; push_cast; ring
  have hd' : (d:ℤ) = T^3+a*T^2-a*T-1 := by
    change (d:ℤ) = T^3 - (b:ℤ)*T^2 + (b:ℤ)*T - 1 at hd
    rw [hd,show (b:ℤ) = -a by unfold b a; push_cast; ring]
    ring
  let A := T+a
  let D := T^2+a*T-a+(d:ℤ)*l
  have hD : (D:ZMod m) = 1 := cubic_residue l hl t T d hT hd'
  let F := fun k => (d:ℤ)*fiveSpike k - ((t:ℤ)^1 * ((m:ℤ)*s k) + (-2*a*s k - s (k+1)))
  have he (k : ℕ) : F k = (d:ℤ)*fiveSpike k - (T*s k - s (k+1)) := by
    unfold F
    rw [hT]
    ring
  refine ⟨d,hlo,hhi,fun i => if i = 0 then -D else -A,?_⟩
  intro F' k
  let V := s k + (l:ℤ)*(T*s k - s (k+1)) -
    (fiveSpike (k+2) + A*fiveSpike (k+1) + D*fiveSpike k)
  have hv : (m:ℤ) ∣ V := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := hsp k
    change (↑(s k + (l:ℤ)*(-2*a*s k - s (k+1)) -
      (fiveSpike (k+2) - a*fiveSpike (k+1) + fiveSpike k)) : ZMod m) = 0 at h
    unfold V A
    rw [hT]
    push_cast at h ⊢
    simp only [hD,ZMod.natCast_self,zero_mul,add_zero]
    linear_combination h
  rw [Int.modEq_iff_dvd,Fin.sum_univ_two]
  simp only [if_true,Fin.val_zero,Fin.val_one,add_zero,one_ne_zero,if_false,Nat.cast_mul]
  change (m:ℤ)*d ∣ -D*F k + -A*F (k+1) - F (k+2)
  have hid : -D*F k + -A*F (k+1) - F (k+2) = (d:ℤ)*V := by
    rw [he,he,he]
    unfold V A D
    have hsk : s (k+3) = s k + a*s (k+1) - a*s (k+2) := hs k
    simp only [Nat.add_assoc,Nat.reduceAdd,hsk]
    linear_combination -s k*hd'
  rw [hid,mul_comm (m:ℤ)]
  exact mul_dvd_mul_left _ hv

end TongWorld.ArithmeticCuts
