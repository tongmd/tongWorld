import TongWorld.WindowMod
import TongWorld.WindowShort
import TongWorld.WindowRound
import TongWorld.WindowBezout
import Mathlib.Algebra.Polynomial.Lifts

/-! # A bounded error on the growing part of the denominator -/

namespace TongWorld.ArithmeticCuts
open Polynomial

def windowMass (L : ℕ) (z : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, |z (k+i+j)|

theorem window_mass_nonneg (L : ℕ) (z : ℕ → ℤ) (k : ℕ) : 0 ≤ windowMass L z k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem window_estimate {L K b M : ℕ} (E Y : ℤ[X])
    (he : E.natDegree < L) (hb : ∀ i < L, |E.coeff i| ≤ (K:ℤ)*b)
    (hy : Y.natDegree < L) (hm : ∀ i < L, |Y.coeff i| ≤ (M:ℤ))
    (z : ℕ → ℤ) (k : ℕ) :
    |oddAct E (oddAct Y z) k| ≤ (b:ℤ) * ((K:ℤ)*M * windowMass L z k) := by
  rw [window_coeff he]
  unfold windowMass
  rw [← mul_assoc,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [window_coeff hy,Finset.mul_sum,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [abs_mul,abs_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (mul_le_mul (hb i (Finset.mem_range.mp hi)) (hm j (Finset.mem_range.mp hj))
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The scalar used to clear the inverse may depend on the scale.
It cancels from the estimate before any uniform constants are chosen. -/
theorem window_error {D K L R t : ℕ} [NeZero D] [Nontrivial (ZMod D)]
    (hk : 0 < K) (hL : 0 < L) (hD : D = t^L)
    (P : ℤ[X]) (hp : P.Monic) (hpL : P.natDegree = L)
    (hi : Irreducible (P.map (Int.castRingHom ℚ)))
    (z : ℕ → ℤ) (hz : oddAct P z = 0)
    (H G : Polynomial (ZMod D)) (hh : H.Monic) (hr : H.natDegree = R)
    (hg : G.Monic) (hc : G.natDegree = L-R)
    (he : P.map (Int.castRingHom (ZMod D)) = H*G) :
    ∃ (A : ℤ[X]) (v : ℕ → ℤ), A.Monic ∧ A.natDegree = R ∧
      (∀ k, (D:ℤ) ∣ oddAct A v k) ∧
      ∀ k, |(D:ℤ)*z k - (K:ℤ)*v k| ≤ (K:ℤ)*↑(t^(L-R):ℕ)*windowMass L z k := by
  obtain ⟨Y,hne,hy,hm,hgY⟩ := window_short hL hD G hg hc
  obtain ⟨b,U,V,hb,hu,hyu⟩ := window_clear P Y hp hpL hi hy hne
  obtain ⟨W,E,hew,hE,hbE⟩ := window_round (D:=D) hk hb U hu
  obtain ⟨A,hA,hdeg,hmon⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).mpr (Polynomial.map_surjective (Int.castRingHom (ZMod D))
      ZMod.intCast_surjective H)) hh
  refine ⟨A,oddAct W (oddAct Y z),hmon,hdeg.trans hr,fun k => ?_,fun k => ?_⟩
  · rw [← Module.End.mul_apply,← map_mul,← Module.End.mul_apply,← map_mul]
    apply window_multiple _ z hz
    rw [he,Polynomial.map_mul,Polynomial.map_mul,hA,mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hgY _)
  · apply le_of_mul_le_mul_left _ (show 0 < (b:ℤ) by positivity)
    rw [← abs_of_pos (show 0 < (b:ℤ) by positivity),← abs_mul,
      window_identity P Y U V W E hyu hew z hz k,abs_of_pos (show 0 < (b:ℤ) by positivity)]
    exact window_estimate E Y hE hbE hy hm z k

end TongWorld.ArithmeticCuts
