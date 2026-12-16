import TongWorld.SeedPerturb

/-! # Attaching a monic factor while lifting one more power of the modulus -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- Shift the entire error by the difference of degrees. Its leading term
has already cancelled, so the shift preserves the desired degree. -/
theorem power_attach_map {p b d : ℕ} (hb : 0 < b)
    (A B F H : ℤ[X]) (ha : A.Monic) (hb' : B.Monic) (hh : H.Monic)
    (dh : H.natDegree = d) (hd : B.natDegree ≤ d)
    (ee : F.natDegree = A.natDegree + B.natDegree) (hf : F.Monic)
    (he : C ((p:ℤ)^b) ∣ A*B-F)
    (hB : B.map (Int.castRingHom (ZMod p)) = X^B.natDegree)
    (hH : H.map (Int.castRingHom (ZMod p)) = X^d) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = d+A.natDegree ∧
      C ((p:ℤ)^(b+1)) ∣ P*B-H*F ∧
      P.map (Int.castRingHom (ZMod p)) = X^d * A.map (Int.castRingHom (ZMod p)) := by
  let k := d-B.natDegree
  have hdeg : (A*B).degree = F.degree := by
    rw [degree_eq_natDegree (ha.mul hb').ne_zero,degree_eq_natDegree hf.ne_zero,
      ha.natDegree_mul hb',ee]
  have ht := degree_sub_lt hdeg (ha.mul hb').ne_zero
    ((ha.mul hb').leadingCoeff.trans hf.leadingCoeff.symm)
  have hlt : ((A*B-F)*X^k).degree < (H*A).degree := by
    rw [degree_mul_X_pow,degree_eq_natDegree (hh.mul ha).ne_zero,hh.natDegree_mul ha,dh]
    refine (WithBot.add_lt_add_right (by simp : (k : WithBot ℕ) ≠ ⊥) ht).trans_eq ?_
    rw [degree_eq_natDegree (ha.mul hb').ne_zero,ha.natDegree_mul hb',← Nat.cast_add]
    exact congrArg Nat.cast (by unfold k; omega)
  have hdif : C (p:ℤ) ∣ H-X^k*B := by
    apply seed_difference (m:=p)
    rw [Polynomial.map_mul,Polynomial.map_pow,map_X,hB,hH,← pow_add,
      Nat.sub_add_cancel hd]
  refine ⟨H*A-(A*B-F)*X^k,(hh.mul ha).sub_of_left hlt,?_,?_,?_⟩
  · rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt),
      hh.natDegree_mul ha,dh]
  · rw [show (H*A-(A*B-F)*X^k)*B-H*F = (A*B-F)*(H-X^k*B) by ring,pow_succ,map_mul]
    exact mul_dvd_mul he hdif
  · obtain ⟨E,hE⟩ := he
    rw [hE,Polynomial.map_sub,Polynomial.map_mul,hH,Polynomial.map_mul,Polynomial.map_mul,map_C]
    simp [zero_pow hb.ne']

/-- Prime-modulus specialization with the reduction of the lifted factor omitted. -/
theorem power_attach {p b d : ℕ} (_hp : p.Prime) (hb : 0 < b)
    (A B F H : ℤ[X]) (ha : A.Monic) (hb' : B.Monic) (hh : H.Monic)
    (dh : H.natDegree = d) (hd : B.natDegree ≤ d)
    (ee : F.natDegree = A.natDegree + B.natDegree) (hf : F.Monic)
    (he : C ((p:ℤ)^b) ∣ A*B-F)
    (hB : B.map (Int.castRingHom (ZMod p)) = X^B.natDegree)
    (hH : H.map (Int.castRingHom (ZMod p)) = X^d) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = d+A.natDegree ∧
      C ((p:ℤ)^(b+1)) ∣ P*B-H*F := by
  obtain ⟨P,hP,dP,h,_⟩ := power_attach_map hb A B F H ha hb' hh dh hd ee hf he hB hH
  exact ⟨P,hP,dP,h⟩

end TongWorld.ArithmeticCuts
