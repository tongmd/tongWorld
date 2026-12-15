import TongWorld.FixedPairing
import TongWorld.CyclicCoordinates
import TongWorld.TorsionSize
import TongWorld.UnitSlices
import TongWorld.AdditionCommute

/-! # The full torsion subgroup divides every sufficiently accurate grid -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    {m d : ℕ} {ε : ℝ}

/-- Each cyclic factor contributes a common divisor with m independently.
There is no requirement that the product of these divisors divide m. -/
theorem torsion_grid_dvd (hm : 2 ≤ m) (he : 0 < ε)
    (hf : MergeFeasible (fun i j : I => i+j) m d ε)
    (hs : 2*(d:ℝ)*((Fintype.card I:ℝ)^2*ε)^Fintype.card I < 1) :
    torsionSize I m ∣ d := by
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨s,hh,_,hc⟩ := addition_slice_commute hm he hf hs
  obtain ⟨hy,hw,P,hc',hl,hr,hp⟩ := unit_slices s hm hh hc
  obtain ⟨k,n,g,hn,hg,hb⟩ := cyclic_coordinates I
  have hd := fixed_pairing n g hm hg hb (P ∘ g) s.y (s.H 0 *ᵥ s.z) hw
    (fun i j => hc' _ _) (fun i => hl _) (fun i => hr _) (fun i => hp (g i))
  rw [torsion_size_eq n g hn hg hb m]
  apply Int.natCast_dvd_natCast.mp
  apply (gcd_product_coprime n (hw 0)).dvd_of_dvd_mul_right
  apply (gcd_product_coprime n hy).dvd_of_dvd_mul_right
  rw [s.pairing_identity]
  exact dvd_mul_of_dvd_right hd _

theorem torsion_grid_lower (hm : 2 ≤ m) (he : 0 < ε)
    (hf : MergeFeasible (fun i j : I => i+j) m d ε) (hd : ¬ torsionSize I m ∣ d) :
    1/(2*((Fintype.card I:ℝ)^2)^Fintype.card I) ≤ (d:ℝ)*ε^Fintype.card I := by
  have hp : 0 < Fintype.card I := Fintype.card_pos
  have hl : 1 ≤ 2*(d:ℝ)*((Fintype.card I:ℝ)^2*ε)^Fintype.card I :=
    le_of_not_gt fun hs => hd (torsion_grid_dvd hm he hf hs)
  rw [div_le_iff₀ (by positivity)]
  rw [mul_pow] at hl
  convert hl using 1
  ring

end TongWorld.ArithmeticCuts
