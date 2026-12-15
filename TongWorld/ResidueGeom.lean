import TongWorld.ResidueCover

/-! # Geometric series and scaling of split covers -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- The geometric series in X^s equals n/s modulo X^s − 1.
This supplies a split cover even if n/s is not a unit. -/
theorem split_cover_geom {n g L R s : ℕ} (hg : 2 ≤ g) (hs : 0 < s)
    (hsn : s ∣ n) (hlt : s < n) (hl : n-s ≤ L) (hr : s ≤ R) :
    SplitCover n g L R (n/s) := by
  let d := n/s
  have hd : 0 < d := Nat.div_pos hlt.le hs
  letI : Fact (1 < g*d) := ⟨lt_of_lt_of_le (show 1 < g from hg) (Nat.le_mul_of_pos_right g hd)⟩
  let H := ∑ i ∈ Finset.range d, ((X : Polynomial (ZMod (g*d)))^s)^i
  let Q := (X^s-1 : Polynomial (ZMod (g*d)))
  have hQ : Q.Monic := by simpa using monic_X_pow_sub_C (1 : ZMod (g*d)) hs.ne'
  have dQ : Q.natDegree = s := by
    simpa using (natDegree_X_pow_sub_C (n := s) (r := (1 : ZMod (g*d))))
  have he : H*Q = X^n-1 := by
    unfold H Q
    rw [geom_sum_mul,← pow_mul,show s*d = n from Nat.mul_div_cancel' hsn]
  have hH : H.Monic := by
    apply hQ.of_mul_monic_right
    rw [he]
    simpa using monic_X_pow_sub_C (1 : ZMod (g*d)) (hs.trans hlt).ne'
  have dH : H.natDegree ≤ L := by
    have h := hH.natDegree_mul hQ
    rw [he,dQ,show (X^n-1 : Polynomial (ZMod (g*d))).natDegree = n by
      simpa using (natDegree_X_pow_sub_C (n := n) (r := (1 : ZMod (g*d))))] at h
    omega
  have hw : Q ∣ C (d : ZMod (g*d)) - H := by
    rw [dvd_sub_comm]
    have hc : C (d : ZMod (g*d)) = ∑ _i ∈ Finset.range d, (1 : Polynomial (ZMod (g*d))) := by
      simp
    rw [hc,← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => sub_one_dvd_pow_sub_one (X^s) i
  refine ⟨_,_,C (d : ZMod (g*d))-H,hH.mul (monic_X_pow (L-H.natDegree)),?_,
    hQ.mul (monic_X_pow (R-s)),?_,?_,?_⟩
  · rw [hH.natDegree_mul (monic_X_pow _),natDegree_X_pow,Nat.add_sub_of_le dH]
  · rw [hQ.natDegree_mul (monic_X_pow _),dQ,natDegree_X_pow,Nat.add_sub_of_le hr]
  · rw [← he]
    exact mul_dvd_mul (dvd_mul_right _ _) hw
  · rw [← he,sub_sub_cancel,mul_comm H Q]
    exact mul_dvd_mul (dvd_mul_right _ _) dvd_rfl

/-- A factor prime to the remaining modulus can be removed by
dividing both parts of the splitting by the same unit. -/
theorem split_cover_scale {n g L R d a : ℕ} (hg : 2 ≤ g) (hd : 0 < d)
    (hc : Nat.Coprime a (g*d)) (hs : SplitCover n g L R (a*d)) :
    SplitCover n g L R d := by
  letI : Fact (1 < g*d) := ⟨lt_of_lt_of_le (show 1 < g from hg) (Nat.le_mul_of_pos_right g hd)⟩
  obtain ⟨P,Q,W,hP,dP,hQ,dQ,h₁,h₂⟩ := hs
  have hdiv : g*d ∣ g*(a*d) := mul_dvd_mul_left g (dvd_mul_left _ _)
  let φ := ZMod.castHom hdiv (ZMod (g*d))
  obtain ⟨u,hu⟩ := ((ZMod.isUnit_iff_coprime a (g*d)).mpr hc).exists_right_inv
  have h₁' := Polynomial.map_dvd φ h₁
  have h₂' := Polynomial.map_dvd φ h₂
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,
    Polynomial.map_one,map_C] at h₁' h₂'
  rw [map_natCast,Nat.cast_mul] at h₂'
  refine ⟨_,_,W.map φ * C u,hP.map φ,(hP.natDegree_map φ).trans dP,
    hQ.map φ,(hQ.natDegree_map φ).trans dQ,?_,?_⟩
  · rw [← mul_assoc]
    exact dvd_mul_of_dvd_left h₁' _
  · have h : C (d:ZMod (g*d)) - W.map φ * C u =
        (C ((a:ZMod (g*d))*d) - W.map φ) * C u := by
      rw [sub_mul,← C_mul,mul_right_comm (a:ZMod (g*d)),hu,one_mul]
    rw [h,← mul_assoc]
    exact dvd_mul_of_dvd_left h₂' _

end TongWorld.ArithmeticCuts
