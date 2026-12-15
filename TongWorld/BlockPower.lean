import TongWorld.BlockShift
import TongWorld.BlockTransfer
import TongWorld.BlockIndices
import TongWorld.BlockAbelian
import TongWorld.ResidueBinomial

/-! # Fixed numerators at prime-power order by a weighted top coefficient -/

namespace TongWorld.ArithmeticCuts

variable {n R p d t : ℕ}

private def blockTag (R u : ℕ) (x : Fin (R+1)) : ℕ × ℕ :=
  (x.val,if u ≤ x.val then 1 else 0)

private def weightedTop (R d : ℕ) (i j k : Fin (R+1)) : ℤ :=
  blockTop R d (blockTag R (R/2) i) (blockTag R (R-R/2) j) (blockTag R (R-R/2) k)

private theorem weighted_form (hr : 0 < R) (d : ℕ) (i j k : Fin (R+1)) :
    weightedTop R d i j k =
    if i.val+j.val+k.val=R-1 then
      (if R/2 ≤ i.val ∨ R-R/2 ≤ j.val ∨ R-R/2 ≤ k.val then 1 else (d:ℤ)) else 0 := by
  simp only [weightedTop,blockTop,blockTag]
  split_ifs <;> first | rfl | contradiction | omega

private theorem weighted_lift (hr : 0 < R) (hp : 0 < p) (hd : 0 < d) :
    ResidueCP (p*d) R (weightedTop R d) := by
  refine block_lift hr hd (Nat.mul_pos hp hd) (blockTag R (R/2))
    (blockTag R (R-R/2)) (blockTag R (R-R/2)) ?_ ?_ ?_ ?_
  all_goals intros; simp only [blockTag] at *; split_ifs <;> omega

private theorem weighted_low (hr : 0 < R) (hR : R < n) (hs : 4*n ≤ 5*R+2)
    (hd : d ≡ 1 [MOD p]) :
    ∃ f g h : Fin n → Fin (R+1), ∀ i j k,
      weightedTop R d (f i) (g j) (h k) ≡ blockLow R i j k [ZMOD (p:ℤ)] := by
  obtain ⟨f,g,h,hfg⟩ := block_reverse hr hR hs
  refine ⟨f,g,h,fun i j k => ?_⟩
  rw [weighted_form hr,← hfg]
  split_ifs <;> first | exact Int.ModEq.refl _ | simpa using Int.natCast_modEq_iff.mpr hd

private theorem weighted_high (hr : 0 < R) (hR : R < n) (d : ℕ) :
    ∃ f g h : Fin n → Fin (R+1), ∀ i j k, weightedTop R d (f i) (g j) (h k) ≡
      topSum (n-1) i j k - blockLow R i j k [ZMOD (d:ℤ)] := by
  obtain ⟨f,g,h,hfg⟩ := block_forward hr hR
  refine ⟨f,g,h,fun i j k => ?_⟩
  rw [weighted_form hr,topSum,← hfg i j k,add_sub_cancel_right]
  split_ifs <;> first | exact Int.ModEq.refl _ | exact (dvd_refl (d:ℤ)).modEq_zero_int | omega

/-- The high part of the binomial tensor can be used as a single
integer error numerator at every denominator congruent to one modulo p. -/
theorem block_power_lift [NeZero n] (hp : p.Prime) (ht : 0 < t) (hn : n = p^t)
    (hr : 0 < R) (hR : R < n) (hs : 4*n ≤ 5*R+2) : FixedLift (ZMod n) p R := by
  obtain ⟨X,Y,Z,hXYZ⟩ := residue_power_binomial hp ht hn
  refine ⟨modeChange (fun i j k : Fin n => topSum (n-1) i j k - blockLow R i j k)
    X Y Z,fun d hd he => ?_⟩
  have hc : Nat.Coprime p d := (Nat.coprime_of_mul_modEq_one 1
    (by simpa using he : d*1 ≡ 1 [MOD p])).symm
  exact block_transfer hc he _ (weighted_lift hr hp.pos hd) _ (blockLow R) X Y Z _
    hXYZ (weighted_low hr hR hs he) (weighted_high hr hR d)

end TongWorld.ArithmeticCuts
