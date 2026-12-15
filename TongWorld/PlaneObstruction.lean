import TongWorld.AdditionCommute
import TongWorld.NormalizedSlices
import TongWorld.PrimeDirections
import TongWorld.PrimePairing
import TongWorld.ScaleGrid

/-! # A square factor in every sufficiently accurate grid on a prime plane -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {p m d : ℕ} [Fact p.Prime] {ε : ℝ}

theorem plane_card : Fintype.card (PrimePlane p) = p^2 := by
  simp [PrimePlane,ZMod.card,sq]

/-- Reducing the correction modulus to p is enough to force two factors of p. -/
theorem plane_grid_dvd (hpm : p ∣ m) (he : 0 < ε)
    (hf : MergeFeasible (fun i j : PrimePlane p => i+j) m d ε)
    (hs : 2*(d:ℝ)*(((p^2:ℕ):ℝ)^2*ε)^(p^2) < 1) : p^2 ∣ d := by
  have hp : p.Prime := Fact.out
  obtain ⟨s,hh,_,hc⟩ := addition_slice_commute hp.two_le he (grid_reduce_modulus hpm hf)
    (by rwa [plane_card])
  have hchar (i : PrimePlane p) : p • i = 0 := by
    ext <;> simp [nsmul_eq_mul]
  obtain ⟨hy,_,hw,hy0,hz0⟩ := prime_directions s hh hchar
  obtain ⟨P,hc',hl,hr,hP⟩ := normalized_slices s hh hc hw hz0
  let w := s.H 0 *ᵥ s.z
  have hpair := plane_pairing (P (1,0)) (P (0,1)) s.y w (hc' _ _) (hl _) (hl _) (hr _)
    hy (fun i => (hw 0 i).trans (hw 0 0).symm) (hP _) (hP _)
  have hwy : ((s.y ᵥ* s.H 0) 0 : ZMod p) ≠ 0 := by
    simpa [vecMul,dotProduct,hh,hy] using hy0
  have hw0 : (w 0 : ZMod p) ≠ 0 := by
    unfold w
    rwa [hw]
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natCast_pow]
  apply (prime_pair_coprime hw0).dvd_of_dvd_mul_right
  apply (prime_pair_coprime hwy).dvd_of_dvd_mul_right
  unfold w
  rw [s.pairing_identity]
  exact dvd_mul_of_dvd_right hpair _

end TongWorld.ArithmeticCuts
