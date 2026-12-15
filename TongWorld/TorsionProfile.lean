import TongWorld.PrimaryCoordinates
import TongWorld.PrimaryEquiv
import TongWorld.PrimaryCounts
import TongWorld.TorsionClasses

/-! # Recovering the group from its torsion sizes and residue exponents -/

namespace TongWorld.ArithmeticCuts

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]

/-- In primary coordinates the torsion count divides the product of all
factor orders. Multiplication by zero counts the whole group. -/
theorem torsion_dvd_order (m : ℕ) : torsionSize I m ∣ Fintype.card I := by
  obtain ⟨_,p,e,_,_,_,ht⟩ := primary_coordinates I
  have hzero : torsionSize I 0 = Fintype.card I := by simp [torsionSize]
  rw [← hzero,ht,ht]
  simp only [Nat.gcd_zero_right]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.gcd_dvd_left _ _

variable (K : Type*) [Fintype K] [DecidableEq K] [AddCommGroup K]

/-- The multiplication kernels determine all prime-power multiplicities,
with no prior equality of the orders of the two groups. -/
theorem torsion_equiv_iff :
    (∀ m : ℕ, 2 ≤ m → torsionSize I m = torsionSize K m) ↔ Nonempty (I ≃+ K) := by
  constructor
  · intro h
    obtain ⟨_,p,e,hp,he,⟨a⟩,ha⟩ := primary_coordinates I
    obtain ⟨_,q,f,hq,hf,⟨b⟩,hb⟩ := primary_coordinates K
    have hcounts := primary_counts p e q f hp he hq hf (fun m hm =>
      (ha m).symm.trans ((h m hm).trans (hb m)))
    obtain ⟨c⟩ := primary_equiv p e q f hcounts
    exact ⟨(a.trans c).trans b.symm⟩
  · rintro ⟨a⟩ m _
    exact torsion_equiv a m

/-- At a common period equal to the order, the residues with smaller
exponent are exactly the multiples of the torsion size. Testing each
of the two sizes as a residue yields both divisibility directions. -/
theorem torsion_profile_iff (h : Fintype.card I = Fintype.card K) :
    (∀ m : ℕ, 2 ≤ m → ∀ r : ℕ, torsionExponent I m (Fintype.card I) r =
      torsionExponent K m (Fintype.card I) r) ↔ Nonempty (I ≃+ K) := by
  rw [← torsion_equiv_iff I K]
  constructor
  · intro hprof m hm
    have hn : 0 < Fintype.card K := Fintype.card_pos
    have he := hprof m hm
    unfold torsionExponent at he
    rw [Nat.gcd_eq_left (torsion_dvd_order I m),h,Nat.gcd_eq_left (torsion_dvd_order K m)] at he
    apply Nat.dvd_antisymm
    · have hr := he (torsionSize K m)
      by_contra hd
      rw [if_neg hd,if_pos (dvd_refl _)] at hr
      omega
    · have hr := he (torsionSize I m)
      by_contra hd
      rw [if_pos (dvd_refl _),if_neg hd] at hr
      omega
  · intro he m hm r
    unfold torsionExponent
    rw [he m hm,h]

end TongWorld.ArithmeticCuts
