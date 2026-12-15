import TongWorld.LargeRoot

/-! # Roots of minus one with room below half the modulus -/

namespace TongWorld.ArithmeticCuts

private theorem root_window_growth (k : ℕ) (hk : 5 ≤ k) :
    (k+2)^2 ≤ 2*(2^k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k+1+2)^2 ≤ 2*(k+2)^2 := by
      nlinarith only [Nat.pow_le_pow_left hk 2]
    rw [pow_succ 2 k]
    omega

/-- The cut count immediately below the triangular threshold works
for every large root, including when all bipartitions are compared. -/
theorem root_window_parameters {p d : ℕ} (hd5 : 5 ≤ d) (hroot : (p:ℤ) ∣ (d:ℤ)^2+1) :
    let K := (d^2-1)/2
    3 ≤ K ∧ 2*K < d^2 ∧ (d-1)^2 ≤ 2*K ∧ (p/2)^2 ≤ 2*(2^(K-1)-1) := by
  let K := (d^2-1)/2
  have hdsq := Nat.pow_le_pow_left hd5 2
  have hk : 6 ≤ K := by unfold K; omega
  have hpred : (d-1)^2 + 2*d = d^2+1 := by
    cases d with
    | zero => omega
    | succ t => rw [Nat.succ_sub_one]; ring
  have hpmax : p ≤ d^2+1 := Nat.le_of_dvd (by positivity) (by exact_mod_cast hroot)
  have hhalfmax : p/2 ≤ K-1+2 := by unfold K; omega
  refine ⟨by omega,?_,?_,?_⟩
  · omega
  · omega
  · exact (Nat.pow_le_pow_left hhalfmax 2).trans (root_window_growth (K-1) (by omega))

/-- Both the root and its distance below half the prime modulus can
be made arbitrarily large. The choice of K leaves 2K just below d². -/
theorem root_window_all (M N : ℕ) :
    ∃ p d K : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ 5 ≤ d ∧ N < d ∧ 2*(d+M) ≤ p ∧
      (p:ℤ) ∣ (d:ℤ)^2+1 ∧ 3 ≤ K ∧ 2*K < d^2 ∧ (d-1)^2 ≤ 2*K ∧
      (p/2)^2 ≤ 2*(2^(K-1)-1) := by
  obtain ⟨p,d,hp,hp5,hd,hhalf,hbig,hroot,_⟩ := large_negative_root ((2*M)^2 + 5 + N)
  have hgap : p ∣ (p-2*d)^2 + 4 := by
    have hdiv : (p:ℤ) ∣ ((p:ℤ)-2*d)^2 + 4 := by
      rw [show ((p:ℤ)-2*d)^2 + 4 = p*((p:ℤ)-4*d) + 4*((d:ℤ)^2+1) by ring]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hroot _)
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hhalf, Nat.cast_mul,
      Nat.cast_ofNat] using hdiv
  have hroom : 2*(d+M) ≤ p := by
    have hle := Nat.le_of_dvd (by positivity) hgap
    by_contra hh
    have := Nat.pow_le_pow_left (by omega : p-2*d ≤ 2*M) 2
    omega
  have hd5 : 5 ≤ d := by omega
  exact ⟨p,d,(d^2-1)/2,hp,hp5,hd5,by omega,hroom,hroot,root_window_parameters hd5 hroot⟩

/-- The same window with the weaker bound using all K coordinates. -/
theorem root_window_above (M N : ℕ) :
    ∃ p d K : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ 5 ≤ d ∧ N < d ∧ 2*(d+M) ≤ p ∧
      (p:ℤ) ∣ (d:ℤ)^2+1 ∧ 0 < K ∧ 2*K < d^2 ∧ (d-1)^2 ≤ 2*K ∧
      (p/2)^2 ≤ 2*(2^K-1) := by
  obtain ⟨p,d,K,hp,hp5,hd,hdN,hroom,hroot,hk,hlt,hprev,hpow⟩ := root_window_all M N
  refine ⟨p,d,K,hp,hp5,hd,hdN,hroom,hroot,by omega,hlt,hprev,hpow.trans ?_⟩
  have hle : 2^(K-1) ≤ (2:ℕ)^K := Nat.pow_le_pow_right (by decide) (Nat.sub_le K 1)
  omega

/-- There are prime moduli and roots with any prescribed margin M
below half the modulus, at the specified number of cuts K. -/
theorem root_window (M : ℕ) :
    ∃ p d K : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ 5 ≤ d ∧ 2*(d+M) ≤ p ∧
      (p:ℤ) ∣ (d:ℤ)^2+1 ∧ 0 < K ∧ 2*K < d^2 ∧ (d-1)^2 ≤ 2*K ∧
      (p/2)^2 ≤ 2*(2^K-1) := by
  obtain ⟨p,d,K,hp,hp5,hd,_,h⟩ := root_window_above M M
  exact ⟨p,d,K,hp,hp5,hd,h⟩

end TongWorld.ArithmeticCuts
