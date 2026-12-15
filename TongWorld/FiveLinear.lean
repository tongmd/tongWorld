import TongWorld.FiveCompanion

/-! # Linear grids for three products on the split five-element cycle -/

namespace TongWorld.ArithmeticCuts

/-- Applying the monic polynomial
(X²−aX+1)(X+2a) + d(1+LX) to the error leaves d times its prescribed
linear combination. Congruences modulo m therefore suffice. -/
private theorem linear_recurrence {m d : ℕ} (a L : ℤ)
    (h0 : (m:ℤ) ∣ 2*a+d+1) (h1 : (m:ℤ) ∣ 1-2*a^2+d*L+a)
    (f : ℕ → ℤ) (hf : ∀ k, f (k+2) = a*f (k+1) - f k) (k : ℕ)
    (hr : (m:ℤ) ∣ f k + L*f (k+1) -
      (fiveSpike (k+3) + a*fiveSpike (k+2) - a*fiveSpike (k+1) - fiveSpike k)) :
    let F := fun i => (d:ℤ)*fiveSpike i - f i
    F (k+3) ≡ -(2*a+d)*F k + -(1-2*a^2+d*L)*F (k+1) + -a*F (k+2)
      [ZMOD ((m*d:ℕ):ℤ)] := by
  obtain ⟨u,hu⟩ := h0
  obtain ⟨v,hv⟩ := h1
  obtain ⟨w,hw⟩ := hr
  dsimp only
  rw [Int.modEq_iff_dvd,Nat.cast_mul]
  refine ⟨w-u*fiveSpike k-v*fiveSpike (k+1), ?_⟩
  linear_combination (d:ℤ)*hw - (d:ℤ)*fiveSpike k*hu - (d:ℤ)*fiveSpike (k+1)*hv +
    hf (k+1) + 2*a*hf k

/-- For a split modulus the rank-three lift can use a denominator
in the progression 5+10l+mt with error O(1/t). -/
theorem five_linear {m l : ℕ} (hm : 2 ≤ m)
    (hl : (m:ℤ) ∣ 5*(5*(l:ℤ)^2 + 5*l + 1)) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^1 ∧
      MultiFeasible (fun i j : ZMod 5 => i+j) m 3 d (B/(t:ℝ)^1) := by
  let a := -5*(l:ℤ)-3
  let L := 5*(l:ℤ)^2+10*l+5
  obtain ⟨f,hf,hg⟩ := five_quad_sequence l hl
  refine ⟨5+10*l+m, five_growth hm (by decide : 0 < 3) 1 0 (fun _ => 0) f _ ?_⟩
  intro t ht
  let d := 5+10*l+m*t
  let c := fun i : Fin 3 =>
    if i = 0 then -(2*a+d) else if i = 1 then -(1-2*a^2+d*L) else -a
  have hlo : t ≤ d := by
    have := Nat.mul_le_mul_right t (by omega : 1 ≤ m)
    unfold d
    omega
  have hhi : d ≤ (5+10*l+m)*t := by
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht) _
  refine ⟨d,by simpa using hlo,by simpa using hhi,c,?_⟩
  have h0 : (m:ℤ) ∣ 2*a+d+1 := by
    refine ⟨t,?_⟩
    unfold a d
    push_cast
    ring
  have h1 : (m:ℤ) ∣ 1-2*a^2+d*L+a := by
    obtain ⟨u,hu⟩ := hl
    refine ⟨(2*(l:ℤ)+1)*u+t*L,?_⟩
    unfold a d L
    push_cast
    linear_combination (2*(l:ℤ)+1)*hu
  intro F k
  have hk := linear_recurrence a L h0 h1 f hf k
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (hg k))
  simpa +decide only [F, Fin.sum_univ_three, c, if_true, if_false, Fin.val_zero, Fin.val_one,
    Fin.val_two, add_zero, mul_zero, zero_add] using hk

end TongWorld.ArithmeticCuts
