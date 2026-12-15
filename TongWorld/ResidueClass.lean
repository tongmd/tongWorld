import TongWorld.ResidueUpper
import TongWorld.ResidueGrowth
import TongWorld.ResidueGeom
import TongWorld.WindowAll

/-! # Transferring the cyclic exponent to prescribed classes -/

namespace TongWorld.ArithmeticCuts

variable {n m R M r g h d s : ℕ} [NeZero n]

/-- The optimal degree is still attainable if the prescribed component
has a splitting with a compatible fixed denominator. -/
theorem residue_level (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) (hM : 0 < M)
    (he : m = g*h) (hd : 0 < d) (hc : Nat.Coprime (g*d) h)
    (hhM : Nat.Coprime h M) (hdr : Nat.gcd d M ∣ r)
    (hs : 1 < g*d → SplitCover n g (cycleLevel n m R) R d) :
    ClassGrowth n m R M r (cycleLevel n m R) := by
  subst m
  obtain ⟨hl,hw,_⟩ := cycle_level_spec hm hr hR
  refine class_growth_bounds hm hr hR hM (hr.trans_le hl)
    (fun he _ hf => cycle_level_bound hm hr hR he hf) ?_
  obtain ⟨C,B,hB,hu⟩ := residue_upper hm hr hl hM hd hc hhM hs
    (fun hh => window_cover_reduce hh (dvd_mul_left h g) hw)
  refine ⟨C,B,hB,fun t ht => ?_⟩
  obtain ⟨D,hD,hf,hg⟩ := hu t ht
  exact ⟨D,hD,hf,by rwa [hg]⟩

/-- Any primes at which the class is not forced to zero to the full
precision of M may divide n or m, provided they do not divide both. -/
theorem residue_class_growth (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) (hM : 0 < M)
    (hc : Nat.Coprime (Nat.gcd n m) (M / Nat.gcd M r)) :
    ClassGrowth n m R M r (cycleLevel n m R) := by
  let K := M / Nat.gcd M r
  have hk : K * Nat.gcd M r = M := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hK : 0 < K := Nat.pos_of_mul_pos_right (show 0 < K * Nat.gcd M r by rwa [hk])
  obtain ⟨g,h,rfl,_,_,hgh,hhK,hgK⟩ := residue_partition (by omega : 0 < m) hK
  have hng : Nat.Coprime n g := by
    refine Nat.coprime_of_dvd fun p hp hpn hpg => ?_
    exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left
      (Nat.dvd_gcd hpn (dvd_mul_of_dvd_left hpg h)) hc) (hgK p hp hpg)
  obtain ⟨hl,hw,_⟩ := cycle_level_spec hm hr hR
  have hs : 1 < g*1 → SplitCover n g (cycleLevel n (g*h) R) R 1 := by
    rw [mul_one]
    exact fun hu => split_cover_free (NeZero.pos n) hu hng
      (window_cover_reduce hu (dvd_mul_right g h) hw)
  obtain ⟨C,B,hB,hu⟩ := residue_upper hm hr hl hK Nat.one_pos (by simpa using hgh) hhK hs
    (fun hh => window_cover_reduce hh (dvd_mul_left h g) hw)
  refine class_growth_bounds hm hr hR hM (hr.trans_le hl)
    (fun he _ hf => cycle_level_bound hm hr hR he hf) ⟨C,B,hB,fun t ht => ?_⟩
  obtain ⟨D,hD,hf,hg⟩ := hu t ht
  have hDK : Nat.Coprime D K := Nat.coprime_iff_gcd_eq_one.mpr (by simpa using hg)
  have hdiv := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left D M) hDK
  exact ⟨D,hD,hf,(hdiv.dvd_of_dvd_mul_left (show Nat.gcd D M ∣ K * Nat.gcd M r
    by rw [hk]; exact Nat.gcd_dvd_right D M)).trans (Nat.gcd_dvd_right M r)⟩

/-- With no prime common to the three moduli the class is arbitrary. -/
theorem residue_free_growth (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) (hM : 0 < M)
    (hc : Nat.Coprime (Nat.gcd n m) M) (r : ℕ) :
    ClassGrowth n m R M r (cycleLevel n m R) :=
  residue_class_growth hm hr hR hM (Nat.Coprime.of_dvd_right
    ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left M r)).symm⟩ hc)

/-- A divisor whose complementary degree fits in the optimal budget
supplies a geometric splitting. Only factors of n/s on the correction
primes impose a divisibility condition. -/
theorem residue_divisor_growth (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) (hM : 0 < M)
    (hs : 0 < s) (hsn : s ∣ n) (hsR : s ≤ R) (hl : n-s ≤ cycleLevel n m R)
    (hc : Nat.gcd (supportedOrder (n/s) m) M ∣ r) :
    ClassGrowth n m R M r (cycleLevel n m R) := by
  have hlt := hsR.trans_lt hR
  have hn := Nat.div_pos hlt.le hs
  obtain ⟨a,he,ha⟩ := supported_order_split hn (by omega : 0 < m)
  have hd : 0 < supportedOrder (n/s) m := Nat.gcd_pos_of_pos_left _ hn
  have hcop : Nat.Coprime a (m * supportedOrder (n/s) m) :=
    Nat.coprime_mul_iff_right.mpr ⟨ha,Nat.Coprime.of_dvd_right
      (Nat.gcd_dvd_right _ _) (ha.pow_right _)⟩
  refine residue_level hm hr hR hM (mul_one m).symm hd (Nat.coprime_one_right _)
    (Nat.coprime_one_left _) hc (fun _ => split_cover_scale hm hd hcop ?_)
  rw [← he]
  exact split_cover_geom hm hs hsn hlt hl hsR

end TongWorld.ArithmeticCuts
