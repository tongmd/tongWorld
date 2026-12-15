import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic

/-! # Products of weighted translation operators on a finite abelian group -/

namespace TongWorld.ArithmeticCuts
open Matrix

/-- A monomial indexed by the exponents of the chosen generators. -/
def orbitWord {J A : Type*} [Fintype J] [CommMonoid A] (X : J → A) (r : J → ℕ) :=
  ∏ j, X j ^ r j

variable {J I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I] [CommRing A] {m : ℕ}
  (ρ : A →+* Matrix I I ℤ) (X : J → A) (n : J → ℕ) (g : J → I) (w : I → ℤ)
  (hw : ∀ j, IsUnit (w j : ZMod m))
  (hp : ∀ i (v : I → ℤ) j, ((ρ (X i) *ᵥ v) j : ZMod m) * (w (j+g i) : ZMod m) =
    (w j : ZMod m) * (v (j+g i) : ZMod m))

private def translates (m : ℕ) (a : A) (x : I) : Prop :=
  ∀ (v : I → ℤ) (j : I), ((ρ a *ᵥ v) j : ZMod m) * (w (j+x) : ZMod m) =
    (w j : ZMod m) * (v (j+x) : ZMod m)

private theorem translates_one : translates ρ w m 1 0 := by
  intro v j
  simp [mul_comm]

include hw in
private theorem translates_mul {a b : A} {x y : I}
    (ha : translates ρ w m a x) (hb : translates ρ w m b y) :
    translates ρ w m (a*b) (x+y) := by
  intro v j
  rw [map_mul,← mulVec_mulVec,← add_assoc]
  apply (hw (j+x)).mul_right_cancel
  rw [mul_right_comm,ha,mul_assoc,hb,mul_right_comm,mul_assoc]

include hw hp

private theorem translates_power (i : J) (k : ℕ) :
    translates ρ w m (X i ^ k) (k • g i) := by
  induction k with
  | zero =>
    rw [pow_zero,zero_smul]
    exact translates_one ρ w
  | succ k ih =>
    rw [pow_succ,succ_nsmul]
    exact translates_mul ρ w hw ih (hp i)

/-- Multiplying generator powers adds their shifts. All intermediate weights cancel. -/
theorem orbit_word_action [Fintype J] (r : J → ℕ) (v : I → ℤ) (j : I) :
    ((ρ (orbitWord X r) *ᵥ v) j : ZMod m) * (w (j+∑ t, r t • g t) : ZMod m) =
      (w j : ZMod m) * (v (j+∑ t, r t • g t) : ZMod m) := by
  classical
  suffices h : ∀ s : Finset J, translates ρ w m (∏ i ∈ s, X i ^ r i) (∑ i ∈ s, r i • g i) from
    h Finset.univ v j
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact translates_one ρ w
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact translates_mul ρ w hw (translates_power ρ X g w hw hp i (r i)) ih

/-- Powers corresponding to periods act as the identity modulo the modulus. -/
theorem orbit_relation (hn : ∀ i, n i • g i = 0) (i : J) (v : I → ℤ) (j : I) :
    (m:ℤ) ∣ (ρ (X i ^ n i - 1) *ᵥ v) j := by
  have h := translates_power ρ X g w hw hp i (n i) v j
  rw [hn,add_zero,mul_comm (w j : ZMod m)] at h
  rw [map_sub,map_one,sub_mulVec,one_mulVec,Pi.sub_apply,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  exact (hw j).mul_right_cancel h

/-- If the exponent box parametrizes the group bijectively, exactly one
word contributes at the origin and its weight is one. -/
theorem orbit_product_origin [Fintype J] [DecidableEq J]
    (hb : Function.Bijective (fun r : ∀ i, Fin (n i) => ∑ i, (r i).val • g i)) :
    ((ρ (∏ i, ∑ k ∈ Finset.range (n i), X i ^ k) *ᵥ (Pi.single 0 1 : I → ℤ)) 0 : ZMod m) = 1 := by
  let e : (∀ i, Fin (n i)) ≃ I := Equiv.ofBijective _ hb
  have hsum : (∏ i, ∑ k ∈ Finset.range (n i), X i ^ k) =
      ∑ r : ∀ i, Fin (n i), orbitWord X (fun i => (r i).val) := by
    simpa only [Fin.sum_univ_eq_sum_range,orbitWord] using
      Fintype.prod_sum (fun i (k : Fin (n i)) => X i ^ k.val)
  rw [hsum,map_sum,mulVec_single_one,transpose_apply,Matrix.sum_apply,Int.cast_sum]
  refine Eq.trans ?_ ((e.sum_comp (fun i => ((Pi.single 0 (1:ℤ) : I → ℤ) i : ZMod m))).trans
    (by simp [Pi.single_apply]))
  apply Finset.sum_congr rfl
  intro r _
  have h := orbit_word_action ρ X g w hw hp (fun i => (r i).val) (Pi.single 0 1) 0
  rw [mulVec_single_one,transpose_apply,zero_add] at h
  apply (hw (e r)).mul_right_cancel
  refine h.trans ?_
  change (w 0 : ZMod m) * ((Pi.single 0 (1:ℤ) : I → ℤ) (e r) : ZMod m) = _
  by_cases hr : e r = 0 <;> simp [Pi.single_apply,hr]

end TongWorld.ArithmeticCuts
