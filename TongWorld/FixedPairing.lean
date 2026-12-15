import TongWorld.CyclicVector
import TongWorld.CommutingCharacter
import TongWorld.OrbitBasis
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Products of common divisors in the pairing of fixed vectors -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {m : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- A unit modulo m can also be cancelled against a product of divisors of m. -/
theorem gcd_product_coprime [NeZero m] (n : J → ℕ) {x : ℤ} (hx : IsUnit (x:ZMod m)) :
    IsCoprime (↑(∏ i, Nat.gcd (n i) m) : ℤ) x := by
  obtain ⟨v,hv⟩ := hx
  let t : ℤ := (↑v⁻¹ : ZMod m).val
  have ht : (t:ZMod m)*x = 1 := by
    rw [← hv]
    unfold t
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,Units.inv_mul]
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (t*x-1) m).mp (by
    rw [Int.cast_sub,Int.cast_mul,Int.cast_one,ht,sub_self])
  have hc : IsCoprime (m:ℤ) x := ⟨-k,t,by linear_combination hk⟩
  apply (hc.pow_left (m := Fintype.card J)).of_isCoprime_of_dvd_left
  rw [← Int.natCast_pow,Int.natCast_dvd_natCast]
  simpa using Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
    (fun j => Nat.gcd (n j) m) (fun _ => m) (fun j _ => Nat.gcd_dvd_right _ _)

variable {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]

/-- The nonzero coordinate of the annihilator lets us read off divisibility
of the scalar relating it to the given fixed vector. -/
theorem fixed_pairing (n : J → ℕ) (g : J → I) (hm : 2 ≤ m)
    (hg : ∀ i, n i • g i = 0)
    (hb : Function.Bijective (fun r : ∀ i, Fin (n i) => ∑ i, (r i).val • g i))
    (P : J → Matrix I I ℤ) (y w : I → ℤ) (hw : ∀ j, IsUnit (w j : ZMod m))
    (hc : ∀ i j, P i * P j = P j * P i)
    (hl : ∀ i, y ᵥ* P i = y) (hr : ∀ i, P i *ᵥ w = w)
    (hp : ∀ i (v : I → ℤ) j, ((P i *ᵥ v) j : ZMod m) * (w (j+g i) : ZMod m) =
      (w j : ZMod m) * (v (j+g i) : ZMod m)) :
    (↑(∏ i, Nat.gcd (n i) m) : ℤ) ∣ y ⬝ᵥ w := by
  letI : Fact (1 < m) := ⟨hm⟩
  obtain ⟨A,inst,ρ,χ,X,hX,hχ,hinj,hleft,hright,hgen⟩ := commuting_character P y w hc hl hr
  simp_rw [← hX] at hp
  obtain ⟨u,hu,hs⟩ := orbit_basis_span ρ X n g w hw hp hb
  have hu' : u ≠ 0 := by intro h; exact hu.ne_zero (by rw [h,Int.cast_zero])
  have hw' : ∃ i, w i ≠ 0 :=
    ⟨0,fun h => (hw 0).ne_zero (by rw [h,Int.cast_zero])⟩
  let e : I → ℤ := Pi.single 0 1
  obtain ⟨η,t,hann,hη,hd⟩ := periodic_annihilator ρ χ w e hinj hright hu' hs hw'
    (by omega : 0 < m) X n hχ hgen (fun i => orbit_relation ρ X n g w hw hp hg i e)
  have he : IsUnit ((ρ η *ᵥ e) 0 : ZMod m) := by
    rw [hη,map_add,map_mul,map_mul,map_pow,map_intCast,map_natCast,← Int.cast_pow,
      add_mulVec,← mulVec_mulVec,← mulVec_mulVec,intCast_mulVec,natCast_mulVec,
      Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,Int.cast_id,
      Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,
      add_zero,Int.cast_pow]
    rw [show ((ρ (∏ i, ∑ k ∈ Finset.range (n i), X i ^ k) *ᵥ e) 0 : ZMod m) = 1 from
      orbit_product_origin ρ X n g w hw hp hb,mul_one]
    exact hu.pow _
  obtain ⟨a,ha⟩ := hs w
  have heq : χ a • (ρ η *ᵥ e) = u • (χ η • w) := by
    have h := congrArg (fun b => ρ b *ᵥ e) (hann a).symm
    change ρ ((χ a:A)*η) *ᵥ e = ρ (a*η) *ᵥ e at h
    rw [mul_comm a η,map_mul,map_mul,map_intCast,← mulVec_mulVec,← mulVec_mulVec,
      Matrix.intCast_mulVec,Int.cast_id,ha,mulVec_smul,hright] at h
    exact h
  have hdiv : (↑(∏ i, Nat.gcd (n i) m) : ℤ) ∣ χ a := by
    apply (gcd_product_coprime n he).dvd_of_dvd_mul_right
    rw [show χ a * (ρ η *ᵥ e) 0 = u*(χ η * w 0) from congrFun heq 0]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
  apply (gcd_product_coprime n hu).dvd_of_dvd_mul_left
  have hl' := congrArg (fun z => y ⬝ᵥ z) ha
  change y ⬝ᵥ ρ a *ᵥ e = y ⬝ᵥ u • w at hl'
  rw [dotProduct_mulVec,hleft,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hl'
  rw [← hl']
  exact dvd_mul_of_dvd_left hdiv _

end TongWorld.ArithmeticCuts
