import TongWorld.CycleSequence

/-! # Complementary integral recurrences on seven labels -/

namespace TongWorld.ArithmeticCuts

def seqQuad (a : ℤ) (x : ℕ → ℤ) (k : ℕ) : ℤ :=
  x (k+2) - a*x (k+1) + x k

def seqCube (c : ℤ) (x : ℕ → ℤ) (k : ℕ) : ℤ :=
  x (k+3) - (c+1)*x (k+2) + (c+1)*x (k+1) - x k

private def sevenCube (c : ℤ) : ℕ → ℤ
  | 0 => c^3+c^2-c
  | 1 => c^2+c
  | 2 => c+1
  | k+3 => (c+1)*sevenCube c (k+2) - (c+1)*sevenCube c (k+1) + sevenCube c k

private def sevenQuad (b : ℤ) : ℕ → ℤ
  | 0 => b^3-b^2-2*b+1
  | 1 => b^2-b-1
  | k+2 => b*sevenQuad b (k+1) - sevenQuad b k

private def sevenFactor (a b c : ℤ) : ℤ :=
  (a-2)*(a-b)*(a-c)*(b-2)*(b-c)

private def sevenS (a b c : ℤ) (k : ℕ) : ℤ :=
  (a-b)*((a-2)*(b-2)*sevenCube c k + (a+b-c-2))

private def sevenV (a b c : ℤ) (k : ℕ) : ℤ :=
  -(a-2)*(a-c)*sevenQuad b k

/-- A polynomial solution of the five initial equations, with the
denominators cleared by one signed factor. -/
private theorem seven_seeds (a b c : ℤ) (k : ℕ) (hk : k < 5) :
    seqQuad a (fun i => sevenFactor a b c * cycleSpike 7 i -
      sevenS a b c (i+1) - sevenV a b c i) k = 0 := by
  have hn : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [seqQuad,cycleSpike,sevenFactor,sevenS,sevenV,sevenCube,sevenQuad] <;> ring

private theorem seven_recur {m : ℕ} (b c : ℤ) (r : ℕ → ℤ)
    (h0 : ∀ k, k < 5 → r k = 0)
    (hq : ∀ k, (m:ℤ) ∣ seqQuad b (seqCube c r) k) :
    ∀ k, (m:ℤ) ∣ r k := by
  intro k
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 5
    · rw [h0 k hk,Int.cast_zero]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hk)
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (hq l)
    simpa only [seqQuad,seqCube,Nat.add_assoc,Nat.reduceAdd,Int.cast_sub,Int.cast_add,
      Int.cast_mul,ih l (by omega),ih (l+1) (by omega),ih (l+2) (by omega),
      ih (l+3) (by omega),ih (l+4) (by omega),mul_zero,sub_zero,add_zero] using hh

private theorem seven_identity (a b c d : ℤ) (u s v : ℕ → ℤ)
    (hs : ∀ k, seqCube c s k = 0) (hv : ∀ k, seqQuad b v k = 0) (k : ℕ) :
    seqQuad b (seqCube c (seqQuad a (fun i => d*u i - s (i+1) - v i))) k =
      d * seqQuad a (seqQuad b (seqCube c u)) k := by
  have hz (i : ℕ) :
      seqQuad b (seqCube c (fun j => d*u j - s (j+1) - v j)) i =
        d * seqQuad b (seqCube c u) i := by
    simp only [seqQuad,seqCube,Nat.add_assoc,Nat.reduceAdd] at hs hv ⊢
    linear_combination -(hs (i+3)) + b * hs (i+2) - hs (i+1)
      - hv (i+3) + (c+1)*hv (i+2) - (c+1)*hv (i+1) + hv i
  have hcomm (f : ℕ → ℤ) :
      seqQuad b (seqCube c (seqQuad a f)) k = seqQuad a (seqQuad b (seqCube c f)) k := by
    simp only [seqQuad,seqCube,Nat.add_assoc,Nat.reduceAdd]
    ring
  rw [hcomm]
  simp only [seqQuad] at hz ⊢
  linear_combination hz (k+2) - a * hz (k+1) + hz k

/-- Clear the initial data for the quadratic and cubic complementary
sequences simultaneously. Only their combined congruence is periodic. -/
theorem seven_companion {m : ℕ} (a b c : ℤ)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (_hc : 3 ≤ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpoly : ∀ k, (m:ℤ) ∣ seqQuad a (seqQuad b (seqCube c (cycleSpike 7))) k) :
    ∃ (d₀ : ℕ) (s v : ℕ → ℤ), 0 < d₀ ∧ (∀ k, seqCube c s k = 0) ∧
      (∀ k, seqQuad b v k = 0) ∧ ∀ k, ((m*d₀:ℕ):ℤ) ∣
        seqQuad a (fun i => (d₀:ℤ)*cycleSpike 7 i - s (i+1) - v i) k := by
  let D := sevenFactor a b c
  have hD : D ≠ 0 := by
    unfold D sevenFactor
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega)
      (sub_ne_zero.mpr hab)) (sub_ne_zero.mpr hac)) (by omega)) (sub_ne_zero.mpr hbc)
  let d₀ := D.natAbs^2
  have hd : (d₀:ℤ) = D^2 := by simp only [d₀,Nat.cast_pow,Int.natCast_natAbs,sq_abs]
  let s := fun i => D * sevenS a b c i
  let v := fun i => D * sevenV a b c i
  have hs (k : ℕ) : seqCube c s k = 0 := by
    simp only [seqCube,s,sevenS]
    rw [sevenCube.eq_4]
    ring
  have hv (k : ℕ) : seqQuad b v k = 0 := by
    simp only [seqQuad,v,sevenV]
    rw [sevenQuad.eq_3]
    ring
  refine ⟨d₀,s,v,pow_pos (Int.natAbs_pos.mpr hD) _,hs,hv,?_⟩
  refine seven_recur b c _ ?_ ?_
  · intro k hk
    have h := seven_seeds a b c k hk
    rw [hd]
    simp only [seqQuad,s,v,D] at h ⊢
    linear_combination sevenFactor a b c * h
  · intro k
    rw [seven_identity a b c _ _ s v hs hv,Nat.cast_mul,mul_comm (m:ℤ)]
    exact mul_dvd_mul_left _ (hpoly k)

end TongWorld.ArithmeticCuts
