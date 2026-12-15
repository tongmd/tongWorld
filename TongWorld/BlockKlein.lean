import TongWorld.BlockAbelian
import TongWorld.ResidueMaps
import TongWorld.RecurrenceTensor

/-! # A common cubic recurrence for the four-element elementary abelian group -/

namespace TongWorld.ArithmeticCuts
namespace BlockKlein

private abbrev Label := ZMod 2 × ZMod 2

/-- The recurrence polynomial is X²(X−u). At u=0 it gives the top
coefficient of a cubic quotient, and at u=1 it separates a linear factor. -/
private def moment (u : ℤ) : ℕ → ℤ
  | 0 => u
  | 1 => 2*u
  | k+2 => u^k

private def table (u : ℤ) (i j k : Fin 3) := moment u (i.val+j.val+k.val)

private theorem table_lift {M : ℕ} (hM : 0 < M) (u : ℤ) : ResidueCP M 3 (table u) := by
  refine recurrence_cp (by decide : 0 < 3) hM ![0,0,u] (moment u) ?_ Fin.val Fin.val Fin.val
  intro k
  simp [Fin.sum_univ_three,moment,pow_succ',Fin.val_two]

private theorem table_congr {m u v : ℤ} (hu : u ≡ v [ZMOD m])
    (A B C : Label → Fin 3 → ℤ) (x y z : Label) :
    modeChange (table u) A B C x y z ≡ modeChange (table v) A B C x y z [ZMOD m] := by
  have h (k : ℕ) : moment u k ≡ moment v k [ZMOD m] := by
    match k with
    | 0 => exact hu
    | 1 => exact hu.mul_left 2
    | k+2 => exact hu.pow k
  simp only [Int.modEq_iff_dvd,modeChange,← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => Finset.dvd_sum fun k _ => ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (h _).dvd _

private def X (i : Label) : ℤ := i.1.val
private def Y (i : Label) : ℤ := i.2.val
private def U (k : Label) := 1 - X k
private def V (k : Label) := 1 - Y k

private def left (i : Label) : Fin 3 → ℤ := ![1,X i,X i*Y i]
private def right (k : Label) : Fin 3 → ℤ := ![1,V k,U k*V k]
private def low (i : Label) : Fin 3 → ℤ := ![Y i,1,X i-1]
private def high (k : Label) : Fin 3 → ℤ := ![U k,1,-U k]

/-- This integer numerator does not depend on the denominator. -/
private def err (i j k : Label) :=
  Y i * Y j + Y i * U k + Y j * U k + (X i + Y i) * (X j + Y j)

private theorem third (a b c : ℤ) : ![a,b,c] (2 : Fin 3) = c := rfl

private theorem split_identity (i j k : Label) :
    modeChange (table 0) left left right i j k + err i j k =
      (X i + X j + U k) * (Y i + Y j + V k) + 2 * (X i * X j + Y i * Y j) := by
  norm_num [modeChange,Fin.sum_univ_three,left,right,table,moment,err,third]
  ring

private theorem error_identity (i j k : Label) :
    modeChange (table 1) (fun x l => -low x l) low high i j k = -err i j k := by
  norm_num [modeChange,Fin.sum_univ_three,low,high,table,moment,err,third]
  ring

private theorem bit :
    ∀ i j k : ZMod 2, (if i+j=k then (1:ℤ) else 0) ≡
      (i.val:ℤ) + j.val + (1 - (k.val:ℤ)) [ZMOD 2] := by decide

private theorem add_congr (i j k : Label) :
    (if i+j=k then (1:ℤ) else 0) ≡ (X i + X j + U k) * (Y i + Y j + V k) [ZMOD 2] := by
  have h := (bit i.1 j.1 k.1).mul (bit i.2 j.2 k.2)
  have he : i + j = k ↔ i.1 + j.1 = k.1 ∧ i.2 + j.2 = k.2 := Prod.ext_iff
  simpa only [he,ite_mul,one_mul,zero_mul,ite_and] using h

end BlockKlein
open BlockKlein

/-- Every odd denominator supports a rank-three lift with one fixed
integer error numerator on the four-element elementary abelian group. -/
theorem block_klein_lift : FixedLift (ZMod 2 × ZMod 2) 2 3 := by
  refine ⟨err,fun d hd he => ?_⟩
  have hc : Nat.Coprime 2 d :=
    (Nat.coprime_of_mul_modEq_one 1 (by simpa using he : d*1 ≡ 1 [MOD 2])).symm
  have hd' : (d:ℤ) ≡ 1 [ZMOD (2:ℤ)] := by simpa using Int.natCast_modEq_iff.mpr he
  have hz : (d:ℤ)+1 ≡ 0 [ZMOD (2:ℤ)] := (hd'.add_right 1).trans (by decide)
  have ho : (d:ℤ)+1 ≡ 1 [ZMOD (d:ℤ)] := by
    simpa only [zero_add] using (dvd_refl (d:ℤ)).modEq_zero_int.add_right 1
  refine residue_cp_modes_crt hc (table_lift (Nat.mul_pos (by decide) hd) ((d:ℤ)+1))
    left left right (fun x l => -low x l) low high _ ?_ ?_
  · intro i j k
    refine Int.ModEq.trans ?_ (table_congr hz left left right i j k).symm
    have h := hd'.mul (add_congr i j k)
    rw [one_mul] at h
    refine (h.sub (Int.ModEq.refl _)).trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨X i * X j + Y i * Y j,?_⟩
    linear_combination split_identity i j k
  · intro i j k
    refine Int.ModEq.trans ?_ (table_congr ho (fun x l => -low x l) low high i j k).symm
    rw [error_identity,Int.modEq_iff_dvd]
    refine ⟨-(if i+j=k then 1 else 0),?_⟩
    ring

end TongWorld.ArithmeticCuts
