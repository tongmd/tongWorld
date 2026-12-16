import TongWorld.PowerSplit
import TongWorld.SeedPerturb
import Mathlib.Tactic.Ring

/-! # An Eisenstein factor cannot be covered by two short primitive factors -/

namespace TongWorld.ArithmeticCuts
open Polynomial

variable {p d : ℕ}

/-- The coefficient at index t contains a second factor of p if each
contributing pair has both entries divisible by p, or one entry zero. -/
private theorem double_cost (A B : ℤ[X]) (t : ℕ)
    (h : ∀ i j : ℕ, i+j=t → A.coeff i = 0 ∨
      (p:ℤ) ∣ A.coeff i ∧ (p:ℤ) ∣ B.coeff j) :
    (p:ℤ)^2 ∣ (A*B).coeff t := by
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro ij hij
  rcases h _ _ (Finset.mem_antidiagonal.mp hij) with h₀|⟨h₁,h₂⟩
  · rw [h₀,zero_mul]
    exact dvd_zero _
  · rw [sq]
    exact mul_dvd_mul h₁ h₂

private theorem before_order (A : ℤ[X]) {i : ℕ}
    (h : X^i ∣ A.map (Int.castRingHom (ZMod p))) (j : ℕ) (hj : j < i) :
    (p:ℤ) ∣ A.coeff j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [coeff_map,Int.coe_castRingHom] using X_pow_dvd_iff.mp h j hj

/-- Even if the product is allowed a further polynomial factor, precision
two forces one of the two primitive factors to have degree at least d. -/
theorem layer_obstruction (hp : p.Prime) (A B H G : ℤ[X])
    (hA : A.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hB : B.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hH : H.map (Int.castRingHom (ZMod p)) = X^d)
    (hc : H.coeff 0 = (p:ℤ))
    (he : C ((p:ℤ)^2) ∣ A*B-H*G) :
    d ≤ A.natDegree ∨ d ≤ B.natDegree := by
  letI : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have eq : A.map f * B.map f = X^d * G.map f := by
    have hx : (A*B-H*G).map f = 0 := by
      obtain ⟨U,hu⟩ := he
      rw [hu,Polynomial.map_mul,map_C]
      simp [f]
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,hH] at hx
    exact sub_eq_zero.mp hx
  obtain ⟨i,j,U,V,hi,hj,hd,ei,ej,eg,hu,hv⟩ :=
    power_split_factors _ _ _ hA hB eq
  have hai := hi.trans natDegree_map_le
  have hbj := hj.trans natDegree_map_le
  by_contra! h
  let t := i+j-d
  have ti : t < i := by omega
  have tj : t < j := by omega
  have td : t < d := by omega
  have hz : (p:ℤ)^2 ∣ (A*B).coeff t := by
    apply double_cost
    intro a b hab
    exact .inr ⟨before_order A ⟨U,ei⟩ a (by omega),before_order B ⟨V,ej⟩ b (by omega)⟩
  have hh : (p:ℤ)^2 ∣ (H*G).coeff t := by
    have hm := (C_dvd_iff_dvd_coeff _ _).mp he t
    rw [coeff_sub] at hm
    exact (dvd_sub_right hz).mp hm
  have h₀ : (p:ℤ)^2 ∣ ((H-C (p:ℤ))*G).coeff t := by
    apply double_cost
    intro a b hab
    by_cases ha : a = 0
    · left
      rw [ha,coeff_sub,coeff_C_zero,hc,sub_self]
    right
    constructor
    · rw [coeff_sub,coeff_C,if_neg ha,sub_zero]
      exact before_order H hH.symm.dvd a (by omega)
    · exact before_order (i:=t) G ⟨U*V,eg⟩ b (by omega)
  rw [sub_mul,coeff_sub,coeff_C_mul] at h₀
  have ht : (p:ℤ)^2 ∣ (p:ℤ)*G.coeff t := (dvd_sub_right hh).mp h₀
  rw [sq] at ht
  have ht' := (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)).mp ht
  have hn : (G.map f).coeff t ≠ 0 := by
    change (G.map (Int.castRingHom (ZMod p))).coeff (i+j-d) ≠ 0
    rw [eg,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self]
    change constantCoeff (U * V) ≠ 0
    rw [_root_.map_mul]
    exact mul_ne_zero hu hv
  apply hn
  rw [coeff_map]
  change (G.coeff t : ZMod p) = 0
  rwa [ZMod.intCast_zmod_eq_zero_iff_dvd]

end TongWorld.ArithmeticCuts
