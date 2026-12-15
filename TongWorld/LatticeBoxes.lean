import TongWorld.LocalLatticeClock
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting coordinatewise multiples

A nonzero vector of multiples in the radius-R box forces the divisor to
be at most R. Dividing all coordinates then embeds these vectors into a
smaller integral box. In a complete residue box the analogous count is exact.
-/

namespace TongWorld.LocalLatticeClock

open scoped Classical
noncomputable section

/-- All nonzero lattice vectors in the closed coordinate box of radius R. -/
def shortBox (d R : ℕ) : Finset (Lattice d) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ)).erase 0

@[simp] theorem mem_shortBox {d R : ℕ} {x : Lattice d} :
    x ∈ shortBox d R ↔ x ≠ 0 ∧ ∀ j, (x j).natAbs ≤ R := by
  rw [shortBox, Finset.mem_erase, Fintype.mem_piFinset]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  rw [Finset.mem_Icc]
  omega

/-- Excluding zero permits the uniform factor 3R, even if the divisor
exceeds R or the box is empty. -/
theorem axis_box_count (d R : ℕ) {k : ℕ} (hk : 0 < k) :
    ((shortBox d R).filter (fun x => ∀ j, (k : ℤ) ∣ x j)).card * k^d ≤ (3*R)^d := by
  let S := (shortBox d R).filter (fun x => ∀ j, (k : ℤ) ∣ x j)
  change S.card * k^d ≤ _
  by_cases h : S.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  have hR : k ≤ R := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨hx,hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨hn,hb⟩ := mem_shortBox.mp hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    have hdiv := Int.natAbs_dvd_natAbs.mpr (hd j)
    rw [Int.natAbs_natCast] at hdiv
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hj) hdiv).trans (hb j)
  let I := Finset.Icc (-((R/k : ℕ) : ℤ)) ((R/k : ℕ) : ℤ)
  let B := Fintype.piFinset fun _ : Fin d => I
  have hsub : S ⊆ B.image (fun y j => (k : ℤ) * y j) := by
    intro x hx
    obtain ⟨hx,hd⟩ := Finset.mem_filter.mp hx
    choose y hy using hd
    refine Finset.mem_image.mpr ⟨y, Fintype.mem_piFinset.mpr ?_, (funext hy).symm⟩
    intro j
    have hb := (mem_shortBox.mp hx).2 j
    rw [hy, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm] at hb
    have hq := (Nat.le_div_iff_mul_le hk).mpr hb
    rw [Finset.mem_Icc]
    omega
  have hI : I.card * k ≤ 3*R := by
    have he : I.card = 2*(R/k)+1 := by rw [Int.card_Icc]; omega
    rw [he, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have hq := Nat.div_mul_le_self R k
    omega
  calc
    _ ≤ B.card * k^d := Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_image_le)
    _ = (I.card * k)^d := by rw [Fintype.card_piFinset_const, mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left hI d

private theorem residue_axis_card {k : ℕ} (hk : 0 < k) (r : ℕ) :
    (Finset.univ.filter (fun a : Fin (k*r) => (k : ℤ) ∣ (a.val : ℤ))).card = r := by
  let f : Fin r → Fin (k*r) := fun a => ⟨k*a.val, Nat.mul_lt_mul_of_pos_left a.isLt hk⟩
  symm
  calc
    _ = (Finset.univ : Finset (Fin r)).card := by simp
    _ = _ := by
      apply Finset.card_bij (fun a _ => f a)
      · intro a _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Int.natCast_dvd_natCast.mpr ⟨a.val,rfl⟩⟩
      · intro a _ b _ hab
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hk (congrArg Fin.val hab))
      · intro b hb
        obtain ⟨u,hu⟩ := Int.natCast_dvd_natCast.mp (Finset.mem_filter.mp hb).2
        have hlt : u < r := Nat.lt_of_mul_lt_mul_left (hu ▸ b.isLt)
        exact ⟨⟨u,hlt⟩, Finset.mem_univ _, Fin.ext hu.symm⟩

/-- The fraction of the residue box divisible by k in each coordinate is
exactly 1/k^d when k divides the modulus. The identity uses no division. -/
theorem residue_multiple_count (d : ℕ) {n k : ℕ} (hk : 0 < k) (hkn : k ∣ n) :
    (Finset.univ.filter (fun x : Fin d → Fin n => ∀ j, (k : ℤ) ∣ ((x j).val : ℤ))).card *
      k^d = n^d := by
  obtain ⟨r,rfl⟩ := hkn
  let I := Finset.univ.filter (fun a : Fin (k*r) => (k : ℤ) ∣ (a.val : ℤ))
  have he : (Finset.univ.filter (fun x : Fin d → Fin (k*r) =>
      ∀ j, (k : ℤ) ∣ ((x j).val : ℤ))) = Fintype.piFinset (fun _ : Fin d => I) := by
    ext x
    simp [I]
  rw [he, Fintype.card_piFinset_const, residue_axis_card hk r, ← mul_pow, Nat.mul_comm r k]

end
end TongWorld.LocalLatticeClock
