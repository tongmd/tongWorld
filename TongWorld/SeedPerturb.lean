import Mathlib.RingTheory.Polynomial.Content
import TongWorld.WindowGlue
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Separating a pair of monic polynomials to first order at a prime -/

namespace TongWorld.ArithmeticCuts
open Polynomial

variable {p : ℕ}

/-- Two integer polynomials with the same reduction differ by a
polynomial multiple of the constant modulus. -/
theorem seed_difference {m : ℕ} {F G : ℤ[X]}
    (h : F.map (Int.castRingHom (ZMod m)) = G.map (Int.castRingHom (ZMod m))) :
    C (m : ℤ) ∣ F - G := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod m) _ = 0
  rw [← coeff_map, Polynomial.map_sub,h,sub_self,coeff_zero]

/-- Reduce a perturbation to keep the degree fixed. A multiplier
recovers the perturbation modulo p squared. -/
private theorem seed_adjust (hp : 0 < p) (F W : ℤ[X]) (hf : F.Monic) :
    ∃ P D B : ℤ[X], P.Monic ∧
      P.map (Int.castRingHom (ZMod p)) = F.map (Int.castRingHom (ZMod p)) ∧
      P*D = F + C (p:ℤ)*W + C (p:ℤ)^2 * B := by
  let c := C (p:ℤ)
  have ht : (c * (W %ₘ F)).degree < F.degree := by
    rw [degree_C_mul (by positivity : (p:ℤ) ≠ 0)]
    exact degree_modByMonic_lt _ hf
  refine ⟨_,1 + c * (W /ₘ F),(W %ₘ F) * (W /ₘ F),hf.add_of_left ht,?_,?_⟩
  · simp [c]
  · unfold c
    rw [modByMonic_eq_sub_mul_div _ hf]
    ring

private theorem seed_monic (P : (ZMod p)[X]) (hp : P.Monic) :
    ∃ F : ℤ[X], F.map (Int.castRingHom (ZMod p)) = P ∧ F.Monic := by
  let f := Int.castRingHom (ZMod p)
  have h : P ∈ lifts f :=
    (mem_lifts P).mpr (Polynomial.map_surjective f ZMod.intCast_surjective P)
  obtain ⟨F,hF,_,hm⟩ := lifts_and_natDegree_eq_and_monic h hp
  exact ⟨F,hF,hm⟩

/-- Any pair of monic polynomials modulo a prime has monic lifts
whose ideal contains p modulo p squared, even with a common factor. -/
theorem seed_perturb (hp : p.Prime) (P Q : (ZMod p)[X]) (hP : P.Monic) (hQ : Q.Monic) :
    ∃ A B U V : ℤ[X], A.Monic ∧ B.Monic ∧
      A.map (Int.castRingHom (ZMod p)) = P ∧ B.map (Int.castRingHom (ZMod p)) = Q ∧
      (B*U+A*V).map (Int.castRingHom (ZMod (p*p))) = C (p : ZMod (p*p)) := by
  letI : Fact p.Prime := ⟨hp⟩
  let G := gcd P Q
  have hG : G.Monic := by
    unfold G
    rw [← normalize_gcd]
    exact monic_normalize (gcd_ne_zero_of_left hP.ne_zero)
  have he := EuclideanDomain.mul_div_cancel' hG.ne_zero (gcd_dvd_left P Q)
  have he' := EuclideanDomain.mul_div_cancel' hG.ne_zero (gcd_dvd_right P Q)
  have hc : IsCoprime (P / G) (Q / G) := isCoprime_div_gcd_div_gcd hQ.ne_zero
  obtain ⟨u,v,huv⟩ := hc
  let f := Int.castRingHom (ZMod p)
  obtain ⟨D,hD,hDm⟩ := seed_monic G hG
  obtain ⟨H,hH,hHm⟩ := seed_monic (P/G) (hG.of_mul_monic_left (by rwa [he]))
  obtain ⟨K,hK,hKm⟩ := seed_monic (Q/G) (hG.of_mul_monic_left (by rwa [he']))
  obtain ⟨U,hU⟩ := Polynomial.map_surjective f ZMod.intCast_surjective u
  obtain ⟨V,hV⟩ := Polynomial.map_surjective f ZMod.intCast_surjective v
  obtain ⟨T,hT⟩ := seed_difference (m:=p) (F:=U*H+V*K) (G:=1) (by
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,hU,hV,hH,hK,huv,
      Polynomial.map_one])
  obtain ⟨A,E,S,hA,ha,ea⟩ := seed_adjust hp.pos (D*H) V (hDm.mul hHm)
  obtain ⟨B,F,W,hB,hb,eb⟩ := seed_adjust hp.pos (D*K) (-U) (hDm.mul hKm)
  refine ⟨A,B,-(F*H),E*K,hA,hB,?_,?_,?_⟩
  · rw [ha,Polynomial.map_mul,hD,hH,he]
  · rw [hb,Polynomial.map_mul,hD,hK,he']
  · have hh : B * -(F*H) + A * (E*K) = C (p:ℤ) + C (p:ℤ)^2 * (T+S*K-W*H) := by
      rw [mul_neg,← mul_assoc,← mul_assoc,eb,ea]
      linear_combination C (p:ℤ) * hT
    rw [hh, Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow, map_C]
    have hz : (p : ZMod (p*p))^2 = 0 := by
      rw [sq,← Nat.cast_mul,ZMod.natCast_self]
    simp only [Int.coe_castRingHom,Int.cast_natCast,← map_pow,hz,map_zero,
      zero_mul,add_zero]

end TongWorld.ArithmeticCuts
