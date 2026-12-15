import TongWorld.PowerResidue
import TongWorld.PowerGap

/-! # Exact fixed-denominator costs at a prime power -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I J : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] [Fintype J] {s R m d : ℕ} {ε : ℝ}
    (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j)) (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hm : IsPrimePow m) (hd : 0 < d)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → ∀ j, (tabulate (C j) Z).rank ≤ R)

include hc hi hn hm hd hz in
theorem power_loss_bound (hf : TensorFeasible (supportTensor e) P m d ε) :
    (s:ℝ) * min ((residueDistance d (activePower m d):ℝ)^2) (Fintype.card J:ℝ) ≤
      (d:ℝ)^2*(ε^2*Fintype.card I) := by
  obtain ⟨hb,hdiv,_⟩ := active_power_spec hm hd
  obtain ⟨_,B,G,Z,E,hP,ha,h,hE⟩ := hf
  rw [support_energy] at hE
  have gap := power_cut_gap_min e C hc hi hn hm.one_lt hd hb hdiv
    (residue_distance_lower d hb.pos) B G Z E (hz Z hP) ha h
  exact gap.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _))

include hn hm hd hp in
theorem power_distance_upper (hr : s ≤ R)
    (herr : (s:ℝ) * (residueDistance d (activePower m d):ℝ)^2 ≤
      (d:ℝ)^2*(ε^2*Fintype.card I)) : TensorFeasible (supportTensor e) P m d ε := by
  obtain ⟨hb,_,hcover⟩ := active_power_spec hm hd
  obtain ⟨hd',B,G,Z,E,hZ,ha,h,hE⟩ := distance_upper e hn hr hm.one_lt hd hb.pos
    hcover ((mul_comm _ _).trans_le herr)
  exact ⟨hd',B,G,Z,E,hp Z hZ,ha,h,hE⟩

include hc hi hn hm hd hp hz in
/-- The threshold is sharp once the number of independent cuts
reaches the squared distance to the active prime power in md. -/
theorem power_fixed_iff (hr : s ≤ R)
    (hk : (residueDistance d (activePower m d))^2 ≤ Fintype.card J) :
    TensorFeasible (supportTensor e) P m d ε ↔
      (s:ℝ) * (residueDistance d (activePower m d):ℝ)^2 ≤ (d:ℝ)^2*(ε^2*Fintype.card I) := by
  refine ⟨fun hf => ?_,power_distance_upper e hn hm hd P hp hr⟩
  have h := power_loss_bound e C hc hi hn hm hd P hz hf
  rwa [min_eq_left (by exact_mod_cast hk :
    (residueDistance d (activePower m d):ℝ)^2 ≤ Fintype.card J)] at h

end TongWorld.ArithmeticCuts
