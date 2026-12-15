import TongWorld.SeedGlobal
import TongWorld.ResidueClass

/-! # Attaining the free exponent with prescribed prime powers -/

namespace TongWorld.ArithmeticCuts
variable {n m M R r : ℕ} [NeZero n]

/-- Only the primes at which the progression prescribes an incomplete
valuation need local initial conditions. Retain their full precision. -/
private theorem seed_progression (hM : 0 < M) (r : ℕ) :
    ∃ J : ℕ, 0 < J ∧ J ∣ M ∧
      (∀ p : ℕ, p.Prime → p ∣ J → p ∣ M / Nat.gcd M r) ∧
      ∀ d, Nat.gcd d J ∣ r → Nat.gcd d M ∣ r := by
  let K := M / Nat.gcd M r
  have hk : K * Nat.gcd M r = M := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hK := Nat.pos_of_mul_pos_right (show 0 < K * Nat.gcd M r by rwa [hk])
  obtain ⟨J,u,he,hJ,_,hJu,hu,hp⟩ := residue_partition hM hK
  refine ⟨J,hJ,⟨u,he⟩,hp,fun d hd => ?_⟩
  have hur : u ∣ r :=
    (hu.dvd_of_dvd_mul_left (show u ∣ K * Nat.gcd M r by rw [hk,he]; exact dvd_mul_left _ _)).trans
      (Nat.gcd_dvd_right _ _)
  rw [he,hJu.gcd_mul]
  exact (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right d J)
    (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right d u) hJu)).mul_dvd_of_dvd_of_dvd hd
    ((Nat.gcd_dvd_right _ _).trans hur)

/-- The full common divisor suffices under local hypotheses at the
primes of M/gcd(M,r), regardless of the powers of those primes in M. -/
theorem seed_class_growth (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) (hM : 0 < M)
    (hd : Nat.gcd (Nat.gcd n m) M ∣ r)
    (hc : ∀ p k : ℕ, p.Prime → p ∣ n → p ∣ M / Nat.gcd M r → 2 ≤ k →
      p^k ∣ m → ¬ p^(k+1) ∣ m → cycleLevel n m R+R=n ∧ ¬ p^k ∣ n) :
    ClassGrowth n m R M r (cycleLevel n m R) := by
  obtain ⟨J,hJ,hJM,hpJ,hlift⟩ := seed_progression hM r
  obtain ⟨g,h,rfl,hg,_,hgh,hhJ,hgJ⟩ := residue_partition (by omega : 0 < m) hJ
  obtain ⟨hl,hw,_⟩ := cycle_level_spec hm hr hR
  have hs : SeedCover n g (cycleLevel n (g*h) R) R (Nat.gcd n g) := by
    rcases (show 1 ≤ g from hg).eq_or_lt with rfl|hg
    · rw [Nat.gcd_one_right]
      exact ⟨_,_,Polynomial.monic_X_pow _,Polynomial.natDegree_X_pow _,
        Polynomial.monic_X_pow _,Polynomial.natDegree_X_pow _,fun _ _ _ _ _ =>
        ⟨0,map_zero _,by simp⟩⟩
    apply seed_global hg _ (window_cover_reduce hg (dvd_mul_right _ _) hw)
    intro p k hp hpn hk hpg hnd
    have hpg' := (dvd_pow_self p (by omega : k ≠ 0)).trans hpg
    have hph := Nat.Coprime.of_dvd_left hpg' hgh
    exact hc p k hp hpn (hpJ p hp (hgJ p hp hpg')) hk (dvd_mul_of_dvd_left hpg _)
      (fun he => hnd ((hph.pow_left _).dvd_of_dvd_mul_right he))
  have hcop := Nat.coprime_mul_iff_left.mpr
    ⟨hgh,Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right n g) hgh⟩
  obtain ⟨C,B,hB,hu⟩ := seed_upper hm hr hl hJ (Nat.gcd_pos_of_pos_right _ hg)
    hcop hhJ hs (fun hx => window_cover_reduce hx (dvd_mul_left h g) hw)
  refine class_growth_bounds hm hr hR hM (hr.trans_le hl)
    (fun he _ hf => cycle_level_bound hm hr hR he hf) ⟨C,B,hB,fun t ht => ?_⟩
  obtain ⟨D,hD,hf,he⟩ := hu t ht
  refine ⟨D,hD,hf,hlift _ ?_⟩
  rw [he]
  apply dvd_trans _ hd
  have hgn := Nat.gcd_dvd_left (Nat.gcd n g) J
  exact Nat.dvd_gcd (Nat.dvd_gcd (hgn.trans (Nat.gcd_dvd_left _ _))
    (hgn.trans ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))))
    ((Nat.gcd_dvd_right _ _).trans hJM)

/-- In particular all active common primes can occur simply in m. -/
theorem seed_simple_growth (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) (hM : 0 < M)
    (hd : Nat.gcd (Nat.gcd n m) M ∣ r)
    (hc : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ M / Nat.gcd M r → ¬ p^2 ∣ m) :
    ClassGrowth n m R M r (cycleLevel n m R) :=
  seed_class_growth hm hr hR hM hd fun p _ hp hpn hpM hk hpg _ =>
    absurd ((pow_dvd_pow p hk).trans hpg) (hc p hp hpn hpM)

end TongWorld.ArithmeticCuts
