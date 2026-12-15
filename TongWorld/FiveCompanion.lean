import TongWorld.FiveSequence

/-! # Two complementary recurrences on the five-element cycle

Put a = −5l−3. The condition on l makes a²+a−1 vanish modulo m.
Consequently the quadratic and cubic below multiply to X⁵−1 modulo m.
We lift their solutions as integer sequences. Only their reductions need
to be periodic.
-/

namespace TongWorld.ArithmeticCuts

variable {m : ℕ}

private theorem five_periodic (n : ℕ) : fiveSpike (n+5) = fiveSpike n := by
  simp only [fiveSpike,Nat.cast_add, ZMod.natCast_self,add_zero]

private def quadSeq (a u v : ℤ) : ℕ → ℤ
  | 0 => u
  | 1 => v
  | k+2 => a * quadSeq a u v (k+1) - quadSeq a u v k

private def cubeSeq (a u v w : ℤ) : ℕ → ℤ
  | 0 => u
  | 1 => v
  | 2 => w
  | k+3 => cubeSeq a u v w k + a*cubeSeq a u v w (k+1) - a*cubeSeq a u v w (k+2)

private theorem split_rel {l : ℤ} (hl : (m:ℤ) ∣ 5*(5*l^2+5*l+1)) :
    (5:ZMod m)*(5*(l:ZMod m)^2+5*l+1) = 0 := by
  simpa only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_one,Int.cast_ofNat]
    using (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hl

/-- An integral solution of the quadratic recurrence whose prescribed
linear combination is the cubic applied to the periodic spike modulo m. -/
theorem five_quad_sequence (l : ℤ) (hl : (m:ℤ) ∣ 5*(5*l^2+5*l+1)) :
    let a := -5*l-3
    let L := 5*l^2+10*l+5
    ∃ f : ℕ → ℤ, (∀ k, f (k+2) = a*f (k+1) - f k) ∧ ∀ k,
      (↑(f k + L*f (k+1) -
        (fiveSpike (k+3) + a*fiveSpike (k+2) - a*fiveSpike (k+1) - fiveSpike k)) : ZMod m) = 0 := by
  intro a L
  let u := 5*l^3+15*l^2+15*l+4
  let v := 5*l^3+10*l^2+5*l
  let f := quadSeq a u v
  have hf (k : ℕ) : f (k+2) = a*f (k+1) - f k := quadSeq.eq_3 ..
  have hp := split_rel hl
  have ha : (a:ZMod m)^2+a-1 = 0 := by
    dsimp [a]
    push_cast
    linear_combination hp
  let r (k : ℕ) : ZMod m := ↑(f k + L*f (k+1) -
    (fiveSpike (k+3) + a*fiveSpike (k+2) - a*fiveSpike (k+1) - fiveSpike k))
  have hrec (k : ℕ) : r (k+2) = a*r (k+1) - r k := by
    unfold r
    simp only [show k+2+3 = k+5 from rfl,five_periodic,Nat.add_assoc]
    norm_num only [Nat.reduceAdd]
    rw [show k+3 = k+1+2 from rfl,hf (k+1)]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    rw [hf k]
    push_cast
    linear_combination ((fiveSpike (k+3) : ZMod m) - fiveSpike (k+2)) * ha
  refine ⟨f,hf,?_⟩
  change ∀ k, r k = 0
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp +decide [r,f,quadSeq,u,v,L,fiveSpike]
      linear_combination ((l:ZMod m)^3+3*l^2+3*l+1)*hp
    | 1 =>
      simp +decide [r,f,quadSeq,u,v,L,a,fiveSpike]
      linear_combination (-5*(l:ZMod m)^4-19*l^3-27*l^2-17*l-4)*hp
    | k+2 => rw [hrec,ih (k+1) (by omega),ih k (by omega),mul_zero,sub_zero]

/-- The cubic companion sequence. Its initial conditions also work
when the two factors have a common root modulo five. -/
theorem five_cube_sequence (l : ℤ) (hl : (m:ℤ) ∣ 5*(5*l^2+5*l+1)) :
    let a := -5*l-3
    ∃ s : ℕ → ℤ, (∀ k, s (k+3) = s k + a*s (k+1) - a*s (k+2)) ∧ ∀ k,
      (↑(s k + l*((-2*a)*s k - s (k+1)) -
        (fiveSpike (k+2) - a*fiveSpike (k+1) + fiveSpike k)) : ZMod m) = 0 := by
  intro a
  let u := 5*l^4+5*l^3-4*l^2+4*l+6
  let v := 5*l^4+10*l^3+16*l^2+15*l+5
  let w := 5*l^4+15*l^3+16*l^2+6*l
  let s := cubeSeq a u v w
  have hs (k : ℕ) : s (k+3) = s k + a*s (k+1) - a*s (k+2) := cubeSeq.eq_4 ..
  have hp := split_rel hl
  have ha : (a:ZMod m)^2+a-1 = 0 := by
    dsimp [a]
    push_cast
    linear_combination hp
  let r (k : ℕ) : ZMod m := ↑(s k + l*((-2*a)*s k - s (k+1)) -
    (fiveSpike (k+2) - a*fiveSpike (k+1) + fiveSpike k))
  have hrec (k : ℕ) : r (k+3) = r k + a*r (k+1) - a*r (k+2) := by
    unfold r
    simp only [Nat.add_assoc,Nat.reduceAdd,five_periodic]
    rw [show k+4 = k+1+3 from rfl, hs (k+1)]
    simp only [Nat.add_assoc,Nat.reduceAdd]
    rw [hs k]
    push_cast
    linear_combination ((fiveSpike (k+3) : ZMod m) - fiveSpike (k+2)) * ha
  refine ⟨s,hs,?_⟩
  change ∀ k, r k = 0
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp +decide [r,s,cubeSeq,u,v,a,fiveSpike]
      linear_combination (2*(l:ZMod m)^4+l^3-2*l^2+2*l+1)*hp
    | 1 =>
      simp +decide [r,s,cubeSeq,v,w,a,fiveSpike]
      linear_combination (2*(l:ZMod m)^4+3*l^3+5*l^2+4*l+1)*hp
    | 2 =>
      simp +decide [r,s,cubeSeq,u,v,w,a,fiveSpike]
      linear_combination (2*(l:ZMod m)^4+4*l^3+5*l^2+3*l)*hp
    | k+3 =>
      rw [hrec,ih (k+2) (by omega),ih (k+1) (by omega),ih k (by omega)]
      simp

end TongWorld.ArithmeticCuts
