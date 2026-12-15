import Mathlib.Algebra.Ring.Periodic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Finite

/-! # Vanishing correlations on finite groups with prime torsion -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [AddCommGroup I] {p : ℕ} [Fact p.Prime]

/-- The ratio of two consecutive values is constant along the progression.
On a progression of length p, the Frobenius identity forces period one. -/
theorem prime_period (b : I → ZMod p) (hb : ∀ x, b x ≠ 0)
    (rb : ∀ x t, b (x+t) * b (x-t) = b x ^ 2) {h : I} (ht : p • h = 0) :
    Function.Periodic b h := by
  let r (x : I) := b (x+h) / b x
  have hr : Function.Periodic r h := by
    intro x
    apply (div_eq_div_iff (hb (x+h)) (hb x)).mpr
    simpa only [add_sub_cancel_right, sq] using rb (x+h) h
  have hstep (x : I) : b (x+h) = r x * b x := (div_mul_cancel₀ _ (hb x)).symm
  intro x
  have hgeom (n : ℕ) : b (x+n • h) = r x ^ n * b x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc, hstep, hr.nsmul n x, ih, pow_succ', mul_assoc]
  have hfinal := hgeom p
  rw [ht, add_zero, ZMod.pow_card, ← hstep] at hfinal
  exact hfinal.symm

/-- Each coset of an order-p subgroup contributes p identical terms. -/
theorem prime_period_zero [Fintype I] (hp : p ∣ Fintype.card I) (b c : I → ZMod p)
    (hb : ∀ x, b x ≠ 0) (hc : ∀ x, c x ≠ 0)
    (rb : ∀ x t, b (x+t) * b (x-t) = b x ^ 2)
    (rc : ∀ x t, c (x+t) * c (x-t) = c x ^ 2) :
    (∑ i, b i*c i) = 0 := by
  classical
  obtain ⟨h,ho⟩ := exists_prime_addOrderOf_dvd_card p hp
  have ht : p • h = 0 := ho ▸ addOrderOf_nsmul_eq_zero h
  let H := AddSubgroup.zmultiples h
  have hcard : Fintype.card H = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples, ho]
  letI : Fintype (I ⧸ H) := Fintype.ofFinite _
  rw [← Fintype.sum_fiberwise (fun i : I => (i : I ⧸ H))]
  apply Finset.sum_eq_zero
  intro a _
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    let e : H ≃ {y : I // (y : I ⧸ H) = (x : I ⧸ H)} :=
      { toFun := fun t => ⟨x+t.val, QuotientAddGroup.eq_iff_sub_mem.mpr
          (by rw [add_sub_cancel_left]; exact t.property)⟩
        invFun := fun y => ⟨y.val-x, QuotientAddGroup.eq_iff_sub_mem.mp y.property⟩
        left_inv := fun t => Subtype.ext (add_sub_cancel_left x t.val)
        right_inv := fun y => Subtype.ext (add_sub_cancel _ _) }
    rw [← e.sum_comp]
    have hsum (t : H) : b (x+t.val)*c (x+t.val) = b x*c x := by
      obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp t.property
      rw [← hn, (prime_period b hb rb ht).zsmul n x, (prime_period c hc rc ht).zsmul n x]
    change (∑ t : H, b (x+t.val)*c (x+t.val)) = 0
    simp only [hsum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]

end TongWorld.ArithmeticCuts
