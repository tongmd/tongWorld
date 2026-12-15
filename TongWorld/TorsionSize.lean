import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.Basic

/-! # Counting the kernel of multiplication in cyclic coordinates -/

namespace TongWorld.ArithmeticCuts

/-- Number of elements killed by multiplication by m. -/
def torsionSize (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I] (m : ℕ) : ℕ :=
  Fintype.card {x : I // m • x = 0}

/-- The digits killed modulo n are the multiples of n/gcd(n,m). -/
private theorem torsion_digit_card {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Fintype.card {r : Fin n // n ∣ m*r.val} = Nat.gcd n m := by
  let d := Nat.gcd n m
  let a := n/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left m hn
  have had : a*d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
  have ha : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a*d by rwa [had])
  have hcop : Nat.Coprime a (m/d) := Nat.coprime_div_gcd_div_gcd hd
  have he (k : ℕ) : n ∣ m*k ↔ a ∣ k := by
    calc
      n ∣ m*k ↔ d*a ∣ d*(m/d*k) := by
        rw [mul_comm d a,had,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)]
      _ ↔ a ∣ m/d*k := Nat.mul_dvd_mul_iff_left hd
      _ ↔ a ∣ k := hcop.dvd_mul_left
  let f : Fin d → {r : Fin n // n ∣ m*r.val} := fun k =>
    ⟨⟨a*k.val,(Nat.mul_lt_mul_of_pos_left k.isLt ha).trans_eq had⟩,
      (he _).mpr (dvd_mul_right _ _)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      exact Fin.ext (Nat.mul_left_cancel ha (congrArg (fun t => t.val.val) h))
    · intro r
      obtain ⟨k,hk⟩ := (he _).mp r.property
      have hlt : k < d := Nat.lt_of_mul_lt_mul_left
        (show a*k < a*d by rw [← hk,had]; exact r.val.isLt)
      exact ⟨⟨k,hlt⟩,Subtype.ext (Fin.ext hk.symm)⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hbij)).symm.trans (Fintype.card_fin d)

/-- In any bijective cyclic coordinate description the order of the
multiplication kernel factors as the product of the individual gcds. -/
theorem torsion_size_eq {J I : Type*} [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I] [AddCommGroup I] (n : J → ℕ) (g : J → I)
    (hn : ∀ i, 0 < n i) (hg : ∀ i, n i • g i = 0)
    (hb : Function.Bijective (fun r : ∀ i, Fin (n i) => ∑ i, (r i).val • g i))
    (m : ℕ) : torsionSize I m = ∏ i, Nat.gcd (n i) m := by
  let f := Equiv.ofBijective (fun r : ∀ i, Fin (n i) => ∑ i, (r i).val • g i) hb
  let z : ∀ i, Fin (n i) := fun i => ⟨0,hn i⟩
  have hz : f z = 0 := by simp [f,z]
  have hmod (i : J) (k : ℕ) : (k % n i) • g i = k • g i := by
    have h := congrArg (fun b : ℕ => b • g i) (Nat.mod_add_div k (n i))
    simpa only [add_smul,mul_comm (n i),mul_smul,hg,smul_zero,add_zero] using h
  have he (r : ∀ i, Fin (n i)) : (∀ i, n i ∣ m*(r i).val) ↔ m • f r = 0 := by
    let t : ∀ i, Fin (n i) := fun i => ⟨(m*(r i).val) % n i,Nat.mod_lt _ (hn i)⟩
    have hmul : f t = m • f r := by
      change (∑ i, (t i).val • g i) = m • ∑ i, (r i).val • g i
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_smul]
      exact hmod i _
    rw [← hmul,← hz,f.apply_eq_iff_eq]
    exact ⟨fun h => funext fun i => Fin.ext (Nat.mod_eq_zero_of_dvd (h i)),
      fun h i => Nat.dvd_of_mod_eq_zero (congrArg Fin.val (congrFun h i))⟩
  let e : {r : ∀ i, Fin (n i) // ∀ i, n i ∣ m*(r i).val} ≃ {x : I // m • x = 0} :=
    Equiv.subtypeEquiv f he
  rw [torsionSize,← Fintype.card_congr e,
    Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun i (r : Fin (n i)) => n i ∣ m*r.val)),
    Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => torsion_digit_card (hn i) m

end TongWorld.ArithmeticCuts
