import TongWorld.MergePrecision

/-! # Orbits of integral lifts of translations on the prime plane -/

namespace TongWorld.ArithmeticCuts
open Matrix

abbrev PrimePlane (p : ℕ) := ZMod p × ZMod p

/-- Sum the first p powers, starting with the identity. -/
def orbitSum (p : ℕ) {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℤ) :=
  ∑ i ∈ Finset.range p, M^i

variable {p : ℕ} [Fact p.Prime]

theorem plane_shift (M : Matrix (PrimePlane p) (PrimePlane p) ℤ) (a : PrimePlane p)
    (h : ∀ i j, (M i j : ZMod p) = if i+a=j then 1 else 0)
    (v : PrimePlane p → ℤ) (i : PrimePlane p) :
    ((M *ᵥ v) i : ZMod p) = v (i+a) := by
  simp [mulVec,dotProduct,h,ite_mul]

theorem plane_power (M : Matrix (PrimePlane p) (PrimePlane p) ℤ) (a : PrimePlane p)
    (h : ∀ i j, (M i j : ZMod p) = if i+a=j then 1 else 0)
    (v : PrimePlane p → ℤ) (n : ℕ) (i : PrimePlane p) :
    ((M^n *ᵥ v) i : ZMod p) = v (i+((n:ZMod p)*a.1,(n:ZMod p)*a.2)) := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,Matrix.one_mulVec,Nat.cast_zero,zero_mul,zero_mul]
    exact congrArg (fun x => (v x:ZMod p)) (add_zero i).symm
  | succ n ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,plane_shift M a h,ih]
    have he : i+a+((n:ZMod p)*a.1,(n:ZMod p)*a.2) =
        i+(((n+1:ℕ):ZMod p)*a.1,((n+1:ℕ):ZMod p)*a.2) := by
      apply Prod.ext <;> simp [add_mul,add_assoc,add_comm,add_left_comm]
    rw [he]

/-- Each translation has period dividing p after reduction. -/
theorem plane_period (M : Matrix (PrimePlane p) (PrimePlane p) ℤ) (a : PrimePlane p)
    (h : ∀ i j, (M i j : ZMod p) = if i+a=j then 1 else 0)
    (v : PrimePlane p → ℤ) (i : PrimePlane p) :
    ((M^p *ᵥ v) i : ZMod p) = v i := by
  rw [plane_power M a h,ZMod.natCast_self,zero_mul,zero_mul]
  exact congrArg (fun x => (v x:ZMod p)) (add_zero i)

/-- Reducing the sum over powers gives the orbit sum on the affine line. -/
theorem plane_orbit (M : Matrix (PrimePlane p) (PrimePlane p) ℤ) (a : PrimePlane p)
    (h : ∀ i j, (M i j : ZMod p) = if i+a=j then 1 else 0)
    (v : PrimePlane p → ℤ) (i : PrimePlane p) :
    ((orbitSum p M *ᵥ v) i : ZMod p) = ∑ j : ZMod p, (v (i+(j*a.1,j*a.2)) : ZMod p) := by
  have he : (orbitSum p M *ᵥ v) i = ∑ n ∈ Finset.range p, (M^n *ᵥ v) i := by
    simp only [orbitSum,mulVec,dotProduct,Matrix.sum_apply,Finset.sum_mul]
    exact Finset.sum_comm
  rw [he,Int.cast_sum]
  apply Finset.sum_bij (fun (n : ℕ) _ => (n : ZMod p))
  · intro n _
    exact Finset.mem_univ _
  · intro x hx y hy hxy
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)] using congrArg ZMod.val hxy
  · intro j _
    exact ⟨j.val, Finset.mem_range.mpr j.val_lt, ZMod.natCast_zmod_val j⟩
  exact fun n _ => plane_power M a h v n i

/-- Two coordinate orbits visit every point exactly once. -/
theorem plane_delta (P Q : Matrix (PrimePlane p) (PrimePlane p) ℤ)
    (hP : ∀ i j, (P i j:ZMod p) = if i+(1,0)=j then 1 else 0)
    (hQ : ∀ i j, (Q i j:ZMod p) = if i+(0,1)=j then 1 else 0)
    (i : PrimePlane p) :
    ((orbitSum p P *ᵥ (orbitSum p Q *ᵥ (Pi.single 0 (1:ℤ)))) i:ZMod p) = 1 := by
  rw [plane_orbit P (1,0) hP]
  have he (x y : ZMod p) : i+(x,0)+(0,y) = i+(x,y) := by
    rw [add_assoc]
    simp
  simp only [plane_orbit Q (0,1) hQ, mul_one,mul_zero,he]
  rw [← Fintype.sum_prod_type']
  have hr := Equiv.sum_comp (Equiv.addLeft i)
    (fun j : PrimePlane p => ((Pi.single 0 (1:ℤ) : PrimePlane p → ℤ) j : ZMod p))
  simpa [Pi.single_apply,he] using hr

end TongWorld.ArithmeticCuts
