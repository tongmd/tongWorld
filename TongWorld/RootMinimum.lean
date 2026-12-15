import TongWorld.PrimeProfile
import TongWorld.PowerDivisor
import TongWorld.RootScale

/-! # Lower certificates for a diagonal tensor near the first precision transition -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I J : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] [Fintype J] {d R p K : ℕ}

/-- When the allowance per label triple is 2/d², feasibility at d
implies exact minimality if all shorter offsets obey the triangular bound. -/
theorem root_minimum (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j)) (hi : ∀ i j, i ≠ j → IndependentBlock e (C i) (C j))
    (hn : Fintype.card I = 3*Fintype.card J) (hr : Fintype.card I = 1 + R)
    (hp : Nat.Prime p) (hd : 5 ≤ d) (hhalf : 2*d ≤ p) (hk : 0 < Fintype.card J)
    (hk' : 2*Fintype.card J < d^2) (hprev : (d-1)^2 ≤ 2*Fintype.card J)
    (P : (Entries A → ℝ) → Prop) (hz : ∀ Z, P Z → ∀ j, (tabulate (C j) Z).rank ≤ R)
    (hf : TensorFeasible (supportTensor e) P p d (rootTolerance d)) (restrict : Bool) :
    tensorMinimum (supportTensor e) P p (rootTolerance d) restrict = d := by
  let S := {k : ℕ | TensorFeasible (supportTensor e) P p k (rootTolerance d) ∧
    (restrict = true → Nat.Coprime k p)}
  have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr (fun h =>
    not_le_of_gt (by omega : d < p) (Nat.le_of_dvd hf.1 h))).symm
  have hmem : d ∈ S := ⟨hf,fun _ => hcop⟩
  change sInf S = d
  refine le_antisymm (Nat.sInf_le hmem) (le_of_not_gt ?_)
  intro hlt
  let k := sInf S
  change k < d at hlt
  obtain ⟨⟨hpos,B,G,Z,E,hZ,ha,h,hE⟩,_⟩ := Nat.sInf_mem (show S.Nonempty from ⟨d,hmem⟩)
  have hq : k^2 ≤ 2*Fintype.card J :=
    (Nat.pow_le_pow_left (by omega : k ≤ d-1) _).trans hprev
  have hbad (x : ℤ) (hx : x.natAbs < k) : ¬ (p:ℤ) ∣ (k:ℤ)-x := by
    intro hx'
    apply neighbor_distance (by omega : k ≤ min k (p-k)) x hx
    exact Int.natCast_dvd_natCast.mp (by simpa using hx')
  have gap := prime_cut_gap e C hc hi hr hp hpos hbad hq B G Z E (hz Z hZ) ha h
  rw [support_energy,hn] at hE
  have hsmall := (root_scale hd hk hk' hhalf).2.2.2.2.2 k hpos
  rw [Nat.cast_one] at gap
  exact (not_le_of_gt hsmall) (gap.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _)))

/-- All cuts and CP rank give the same, strictly larger, middle-branch
denominator on a diagonal with sufficiently many coordinates. -/
theorem root_all_cuts (L : Type*) [Fintype L]
    (hn : Fintype.card I = 3*K) (hr : Fintype.card I = 1+R)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hd : 5 ≤ d) (hhalf : 2*d ≤ p) (hk : 0 < K)
    (hk' : 2*K < d^2) (hall : (p/2)^2 ≤ 2*(2^Fintype.card L-1)) (restrict : Bool) :
    let T := supportTensor (manyDiagonalWords I L)
    let ε := rootTolerance d
    let a := manyBudget p 1 (3*K) ε
    p/2 < a ∧ tensorMinimum T (CPBound R) p ε restrict = a ∧
      tensorMinimum T (EveryCut R) p ε restrict = a := by
  obtain ⟨he,_,hu,hu',hm,_⟩ := root_scale hd hk hk' hhalf
  have h := diagonal_prime_profile_half L hr (by decide) (by omega) hp hp5 hall he restrict
  have hprof : primeProfile p 1 (Fintype.card I) (rootTolerance d) =
      manyBudget p 1 (3*K) (rootTolerance d) := by
    simp only [primeProfile,hn,Nat.cast_one,if_neg (not_le_of_gt hu),if_pos hu']
  rw [hprof] at h
  exact ⟨hm,h⟩

end TongWorld.ArithmeticCuts
