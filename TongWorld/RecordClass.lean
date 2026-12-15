import TongWorld.RecordPrimes
import TongWorld.RecordGCD

/-! # Denominators in prescribed residue classes -/

namespace TongWorld.ArithmeticCuts
open Filter Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {m d L r : ℕ} {ε : ℝ} {D : I → I → I}

/-- The denominator only needs to clear the product. The residue condition
is imposed on this stipulated grid size, prior to reducing the entries. -/
def classMinimum (D : I → I → I) (m L r : ℕ) (ε : ℝ) : ℕ :=
  sInf {d | MergeFeasible D m d ε ∧ d ≡ r [MOD L]}

def classExponent (N m L r : ℕ) : ℕ :=
  if Nat.gcd (Nat.gcd N m) L ∣ r then N-1 else N

theorem grid_multiple {e : ℕ} (hf : MergeFeasible D m d ε) (he : 0 < e) (hde : d ∣ e) :
    MergeFeasible D m e ε := by
  obtain ⟨hd,a,b,c,A,G,E,ha,ht,hE⟩ := hf
  obtain ⟨u, rfl⟩ := hde
  refine ⟨he,a,b,c,fun i j k => A i j k * u,G,E,?_,ht,hE⟩
  intro i j k
  rw [ha,div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring

/-- The Chinese remainder theorem gives the requested residue at a cost
bounded by the period L, including for residue zero. -/
theorem grid_class_lift (hL : 0 < L) (hf : MergeFeasible D m d ε)
    (hr : Nat.gcd d L ∣ r) :
    ∃ e : ℕ, MergeFeasible D m e ε ∧ e ≡ r [MOD L] ∧ e ≤ d*L := by
  have hd := hf.1
  let k := Nat.chineseRemainder' hr.zero_modEq_nat
  have hkd : d ∣ k.val := Nat.modEq_zero_iff_dvd.mp k.property.1
  have hkl : k.val ≡ r [MOD L] := k.property.2
  by_cases hz : k.val = 0
  · rw [hz] at hkl
    exact ⟨_,grid_multiple hf (Nat.mul_pos hd hL) (dvd_mul_right d L),
      (dvd_mul_left L d).modEq_zero_nat.trans hkl,le_rfl⟩
  have hle : Nat.lcm d L ≤ d*L := Nat.le_of_dvd (by positivity)
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  exact ⟨_,grid_multiple hf (Nat.pos_of_ne_zero hz) hkd,hkl,
    (Nat.chineseRemainder'_lt_lcm hr.zero_modEq_nat hd.ne' hL.ne').le.trans hle⟩

/-- An order-optimal family attaining the least common part with L. -/
def ClassWitness (D : I → I → I) (m L : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ d : ℕ, MergeFeasible D m d ε ∧
      Nat.gcd d L = Nat.gcd (Nat.gcd (Fintype.card I) m) L ∧
      (d:ℝ)*ε^(Fintype.card I-1) ≤ C

variable {H : Type*} [Group H] [MulAction H I] (o : I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
include ht hD

/-- The usual determinant witness works for every period dividing m. -/
theorem record_class_witness (hm : 2 ≤ m) (hL : L ∣ m) : ClassWitness D m L := by
  obtain ⟨C,hC,h⟩ := record_factored_upper o D ht hD hm
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨q,hf,hc,hb⟩ := h ε he hu
  refine ⟨_,hf,?_,hb⟩
  rw [(Nat.Coprime.of_dvd_right hL hc).gcd_mul_right_cancel,Nat.gcd_assoc,
    Nat.gcd_eq_right hL]

/-- A denominator coprime to L is available at exponent N by increasing
the modulus to mL and absorbing L into the correction. -/
theorem record_class_full (hm : 2 ≤ m) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible D m d ε ∧ Nat.Coprime d L ∧
        (d:ℝ)*ε^Fintype.card I ≤ C := by
  have hp : 2 ≤ m*L := hm.trans (Nat.le_mul_of_pos_right _ hL)
  obtain ⟨C,hC,h⟩ := record_upper o D ht hD hp true
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨d,⟨hd,a,b,c,A,G,E,ha,hg,hE⟩,hc,hb⟩ := h ε he hu
  refine ⟨d,⟨hd,a,b,c,A,fun i j k => L*G i j k,E,ha,?_,hE⟩,
    Nat.Coprime.of_dvd_right (dvd_mul_left _ _) (hc rfl),?_⟩
  · intro i j k
    simpa only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_assoc] using hg i j k
  apply le_trans _ hb
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_of_le_one he.le hu (by unfold recordExponent; split <;> omega)

/-- For a compatible class use the smaller exponent. For every other
class a denominator coprime to L can be moved into that class. -/
theorem record_class_upper (hm : 2 ≤ m) (hL : 0 < L) (hw : ClassWitness D m L) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible D m d ε ∧ d ≡ r [MOD L] ∧
        (d:ℝ)*ε^classExponent (Fintype.card I) m L r ≤ C := by
  have hr : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible D m d ε ∧ Nat.gcd d L ∣ r ∧
        (d:ℝ)*ε^classExponent (Fintype.card I) m L r ≤ C := by
    unfold classExponent
    split
    next hdiv =>
      obtain ⟨C,hC,h⟩ := hw
      refine ⟨C,hC,fun ε he hu => ?_⟩
      obtain ⟨d,hf,hg,hb⟩ := h ε he hu
      exact ⟨d,hf,hg.symm ▸ hdiv,hb⟩
    next =>
      obtain ⟨C,hC,h⟩ := record_class_full o ht hD hm hL
      refine ⟨C,hC,fun ε he hu => ?_⟩
      obtain ⟨d,hf,hg,hb⟩ := h ε he hu
      exact ⟨d,hf,hg.gcd_eq_one.symm ▸ one_dvd r,hb⟩
  obtain ⟨C,hC,h⟩ := hr
  refine ⟨C*L,by positivity, fun ε he hu => ?_⟩
  obtain ⟨d,hf,hdiv,hb⟩ := h ε he hu
  obtain ⟨e,hf',hr',hle⟩ := grid_class_lift hL hf hdiv
  refine ⟨e,hf',hr',le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
    (by positivity)) ?_⟩
  rw [Nat.cast_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end
end TongWorld.ArithmeticCuts
