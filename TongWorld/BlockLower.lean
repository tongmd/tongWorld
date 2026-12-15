import TongWorld.BlockCross
import TongWorld.BlockFlatten
import TongWorld.BlockMoments
import TongWorld.BlockNullity
import TongWorld.MultiSpacing
import TongWorld.MultiExponent

/-! # A stronger denominator obstruction in unit classes -/

namespace TongWorld.ArithmeticCuts

variable {n m p e R L d M r : ℕ} [NeZero n] {ε : ℝ}

theorem block_unit_obstruction (hp : p.Prime) (hn : n = p^e) (hm : p ∣ m)
    (hd : ¬ p ∣ d) (hr : R ≤ L) (hl : L < n)
    (hf : MultiFeasible (fun i j : ZMod n => i+j) m R d ε)
    (hlt : (d:ℝ)^R * ((n:ℝ) * |ε|)^(L+1) < 1) :
    2*n ≤ R+2*L := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,B,he,ha,hb,ha',hb'⟩ := block_flatten hm hl hf hlt
  have hu : (d:ZMod p) ≠ 0 := mt (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hd
  obtain ⟨y,hy,hs,hky⟩ := block_short hl _ hb'
  obtain ⟨z,hz,ht,hkz⟩ := block_short hl _ (ha'.trans hr)
  have he' (i j k) : B i j k + A i j k = (d:ZMod p)*(if i+j=k then 1 else 0) :=
    (add_comm _ _).trans (he i j k)
  have h := block_nullity (Nat.sub_le n L) _ _ ha hb (block_disjoint hu he)
    (fun x hx => block_moments hn (Nat.sub_add_cancel hl.le).le x y hy hs
      (block_cross hu he x y hx hky))
    (fun x hx => block_moments hn (Nat.sub_add_cancel hl.le).le x z hz ht
      (block_cross hu he' x z hx hkz))
  omega

/-- The spacing bound takes over from the moment bound at two thirds of n. -/
def unitLevel (n R : ℕ) := max R (n-R/2)

theorem block_unit_bound (hp : p.Prime) (hn : n = p^e) (hm : p ∣ m)
    (hm' : 2 ≤ m) (hd : ¬ p ∣ d) (hR : R < n) (he : 0 < ε)
    (hf : MultiFeasible (fun i j : ZMod n => i+j) m R d ε) :
    1 ≤ (d:ℝ)^R * ((n:ℝ)*ε)^unitLevel n R := by
  have hnpos := NeZero.pos n
  unfold unitLevel
  rcases le_or_gt (n-R/2) R with h|h
  · rw [max_eq_left h,← mul_pow]
    have hs := multi_spacing hm' he (by rwa [ZMod.card]) hf
    rw [ZMod.card,div_le_iff₀ (by positivity)] at hs
    exact one_le_pow₀ (hs.trans_eq (by ring))
  · rw [max_eq_right h.le]
    apply le_of_not_gt
    intro hh
    have hlt : (d:ℝ)^R * ((n:ℝ)*|ε|)^(n-R/2-1+1) < 1 := by
      rwa [abs_of_pos he,show n-R/2-1+1=n-R/2 by omega]
    have := block_unit_obstruction hp hn hm hd (by omega : R ≤ n-R/2-1) (by omega) hf hlt
    omega

/-- Every member of the class is a unit at p, even when m has other factors. -/
theorem block_class_bound (hp : p.Prime) (hn : n = p^e) (hm : p ∣ m)
    (hm' : 2 ≤ m) (hM : 0 < M) (hPM : p ∣ M) (hu : ¬ p ∣ r)
    (hr : 0 < R) (hR : R < n) (he : 0 < ε) :
    1/(n:ℝ)^unitLevel n R ≤
      (multiMinimum (fun i j : ZMod n => i+j) m R M r ε:ℝ)^R * ε^unitLevel n R := by
  obtain ⟨hf,hc⟩ := multi_minimum_spec (ZMod n) hr hm' hM r he
  have h := block_unit_bound hp hn hm hm' (mt (hc.dvd_iff hPM).mp hu) hR he hf
  have hnpos := NeZero.pos n
  rw [mul_pow] at h
  rw [div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

end TongWorld.ArithmeticCuts
