import TongWorld.SeedCover

/-! # Multiplication of coprime recurrence prescriptions -/

namespace TongWorld.ArithmeticCuts
open Polynomial

variable {n m L R d a b : ℕ}

theorem seed_glue (hm : 1 < m*d) (hb' : 1 < a*b) (hc : Nat.Coprime (m*d) (a*b))
    (hx : SeedCover n m L R d) (hy : SeedCover n a L R b) :
    SeedCover n (m*a) L R (d*b) := by
  letI : Fact (1 < m*d) := ⟨hm⟩
  letI : Fact (1 < a*b) := ⟨hb'⟩
  let f := Int.castRingHom (ZMod (m*d))
  let g := Int.castRingHom (ZMod (a*b))
  obtain ⟨A,B,ha,da,hb,db,hz⟩ := hx
  obtain ⟨H,K,hh,dh,hk,dk,hw⟩ := hy
  obtain ⟨F,hF,dF,hA,hH⟩ := window_monic_crt hc _ _ (ha.map f)
    ((ha.natDegree_map f).trans da) (hh.map g) ((hh.natDegree_map g).trans dh)
  obtain ⟨G,hG,dG,hB,hK⟩ := window_monic_crt hc _ _ (hb.map f)
    ((hb.natDegree_map f).trans db) (hk.map g) ((hk.natDegree_map g).trans dk)
  refine ⟨F,G,hF,dF,hG,dG,fun P Q hp hP hQ => ?_⟩
  have hd : m*d ∣ m*a*(d*b) := mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hd' : a*b ∣ m*a*(d*b) := mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _)
  obtain ⟨z,hz₀,hz₁⟩ := hz P Q hp ((window_restrict hd hP).trans hA)
    ((window_restrict hd hQ).trans hB)
  obtain ⟨w,hw₀,hw₁⟩ := hw P Q hp ((window_restrict hd' hP).trans hH)
    ((window_restrict hd' hQ).trans hK)
  exact residue_combine hc (Nat.coprime_one_left _) hw₀ hz₀ (by simpa using hw₁) hz₁

end TongWorld.ArithmeticCuts
