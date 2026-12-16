import TongWorld.PowerObstruction
import Mathlib.Tactic.LinearCombination

/-! # Removing a layer at the cost of one power of p -/

namespace TongWorld.ArithmeticCuts
open Polynomial
variable {p d b : ℕ}

private theorem vanishing (P : ℤ[X]) (h : C (p:ℤ) ∣ P) :
    P.map (Int.castRingHom (ZMod p)) = 0 := by
  obtain ⟨U,rfl⟩ := h
  simp

private theorem extract_p (P : ℤ[X]) (h : P.map (Int.castRingHom (ZMod p)) = 0) :
    C (p:ℤ) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod p) _ = 0
  rw [← coeff_map,h,coeff_zero]

/-- Multiplication by a primitive polynomial of degree less than d can
lose at most one power of p modulo an Eisenstein polynomial of degree d. -/
theorem layer_descent (hp : p.Prime) (B H : ℤ[X]) (hb : B.natDegree < d)
    (hB : B.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hH : H.map (Int.castRingHom (ZMod p)) = X^d) (hc : H.coeff 0 = (p:ℤ))
    (S T : ℤ[X]) (hs : S.natDegree < d)
    (he : C ((p:ℤ)^(b+1)) ∣ S*B-H*T) :
    C ((p:ℤ)^b) ∣ S ∧ C ((p:ℤ)^b) ∣ T := by
  letI : Fact p.Prime := ⟨hp⟩
  induction b generalizing S T with
  | zero => simp
  | succ b ih =>
    have h₂ : C ((p:ℤ)^2) ∣ S*B-H*T := by
      exact (map_dvd C (pow_dvd_pow (p:ℤ) (by omega : 2 ≤ b+1+1))).trans he
    have hS : S.map (Int.castRingHom (ZMod p)) = 0 := by
      by_contra h
      rcases layer_obstruction hp S B H T h hB hH hc h₂ with h'|h' <;> omega
    have hT : T.map (Int.castRingHom (ZMod p)) = 0 := by
      have hz := vanishing _ ((map_dvd C (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0))).trans h₂)
      rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,hS,hH,zero_mul,
        sub_eq_zero,eq_comm] at hz
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ X_ne_zero)
    obtain ⟨U,rfl⟩ := extract_p S hS
    obtain ⟨V,rfl⟩ := extract_p T hT
    have hC : C (p:ℤ) ≠ 0 := C_ne_zero.mpr (by exact_mod_cast hp.ne_zero)
    have hu : U.natDegree < d := by
      by_cases hu : U = 0
      · simp [hu,show 0 < d by omega]
      rw [natDegree_mul hC hu,natDegree_C,zero_add] at hs
      exact hs
    have hu' : C ((p:ℤ)^(b+1)) ∣ U*B-H*V := by
      rw [pow_succ' _ (b+1),map_mul,
        show C (p:ℤ)*U*B-H*(C (p:ℤ)*V) = C (p:ℤ)*(U*B-H*V) by ring] at he
      exact (mul_dvd_mul_iff_left hC).mp he
    obtain ⟨h₁,h₂⟩ := ih U V hu hu'
    rw [pow_succ',map_mul]
    exact ⟨mul_dvd_mul_left _ h₁,mul_dvd_mul_left _ h₂⟩

/-- The other factor is short. Removing the layer by monic division
preserves primitivity and gives a cover at the next lower precision. -/
theorem layer_peel (hp : p.Prime) (hk : 0 < b) (A B H G : ℤ[X])
    (hA : A.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hB : B.map (Int.castRingHom (ZMod p)) ≠ 0) (hb : B.natDegree < d)
    (hm : H.Monic) (hd : H.natDegree = d)
    (hH : H.map (Int.castRingHom (ZMod p)) = X^d) (hc : H.coeff 0 = (p:ℤ))
    (he : C ((p:ℤ)^(b+1)) ∣ A*B-H*G) :
    d ≤ A.natDegree ∧ ∃ Q : ℤ[X], Q.natDegree = A.natDegree-d ∧
      Q.map (Int.castRingHom (ZMod p)) ≠ 0 ∧ C ((p:ℤ)^b) ∣ Q*B-G := by
  have h₂ := (map_dvd C (pow_dvd_pow (p:ℤ) (by omega : 2 ≤ b+1))).trans he
  have hle := (layer_obstruction hp A B H G hA hB hH hc h₂).resolve_right (not_le.mpr hb)
  have hn : H ≠ 1 := fun h => by rw [h,natDegree_one] at hd; omega
  have hs := natDegree_modByMonic_lt A hm hn
  rw [hd] at hs
  have ht : C ((p:ℤ)^(b+1)) ∣ (A %ₘ H)*B-H*(G-(A /ₘ H)*B) := by
    rw [modByMonic_eq_sub_mul_div A hm,show (A-H*(A /ₘ H))*B-H*(G-(A /ₘ H)*B) = A*B-H*G by ring]
    exact he
  obtain ⟨hr,hq⟩ := layer_descent hp B H hb hB hH hc _ _ hs ht
  refine ⟨hle,A /ₘ H,by rw [natDegree_divByMonic A hm,hd],?_,?_⟩
  · have hz := vanishing _ ((map_dvd C (dvd_pow_self (p:ℤ) hk.ne')).trans hr)
    intro hzero
    rw [modByMonic_eq_sub_mul_div A hm,Polynomial.map_sub,Polynomial.map_mul,hzero,
      mul_zero,sub_zero] at hz
    exact hA hz
  · rwa [← neg_sub G, dvd_neg]

end TongWorld.ArithmeticCuts
