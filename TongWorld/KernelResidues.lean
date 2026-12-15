import TongWorld.RecordQuotient

/-! # Counting residues in a finite-index lattice

The lattice quotient has exponent dividing its cardinality n, so the
quotient map descends to the full residue box with addition modulo n.
Each of the n fibres has the same size as the kernel.
-/

namespace TongWorld.RecordQuotient

open LocalLatticeClock
open scoped Classical
noncomputable section

variable {d n : ℕ}

/-- Least nonnegative representative in each coordinate. -/
def residueVector (x : Fin d → Fin n) : Lattice d := fun j => ((x j).val : ℤ)

/-- Order of the marked translation on the quotient. -/
def axisOrder (K : Kernel d) (i : Fin d) := addOrderOf (projection K (unitStep i))

theorem axisOrder_dvd (K : Kernel d) (i : Fin d) : axisOrder K i ∣ K.index := by
  rw [AddSubgroup.index_eq_card]
  exact addOrderOf_dvd_natCard _

theorem axisOrder_mem_iff (K : Kernel d) (i : Fin d) (g : ℤ) :
    g • unitStep i ∈ K ↔ ((axisOrder K i : ℤ) ∣ g) := by
  rw [axisOrder, addOrderOf_dvd_iff_zsmul_eq_zero, ← map_zsmul]
  exact (QuotientAddGroup.eq_zero_iff _).symm

private def reduceBox (d n : ℕ) [NeZero n] : Lattice d →+ (Fin d → Fin n) :=
  Pi.addMonoidHom fun i =>
    (Int.castAddHom (Fin n)).comp (Pi.evalAddMonoidHom (fun _ => ℤ) i)

private theorem box_rightInverse [NeZero n] :
    Function.RightInverse residueVector (reduceBox d n) := by
  intro x
  funext i
  change (((x i).val : ℤ) : Fin n) = x i
  rw [Int.cast_natCast, Fin.cast_val_eq_self]

private theorem box_kernel_le [NeZero n] (K : Kernel d) (hK : K.index = n) :
    (reduceBox d n).ker ≤ (projection K).ker := by
  rw [projection_kernel]
  intro m hm
  have hd (i : Fin d) : (n:ℤ) ∣ m i :=
    (CharP.intCast_eq_zero_iff (Fin n) n (m i)).mp
      (congrFun (AddMonoidHom.mem_ker.mp hm) i)
  choose v hv using hd
  have he : m = K.index • v := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, hK, hv]
  rw [he]
  exact K.nsmul_index_mem v

/-- An index-n subgroup contains exactly a 1/n fraction of the full
residue box. The product form also covers the zero-dimensional case. -/
theorem kernel_residue_card (hn : 0 < n) (K : Kernel d) (hK : K.index = n) :
    (Finset.univ.filter (fun x : Fin d → Fin n => residueVector x ∈ K)).card * n = n^d := by
  letI : NeZero n := ⟨hn.ne'⟩
  let φ : (Fin d → Fin n) →+ (Lattice d ⧸ K) :=
    (reduceBox d n).liftOfRightInverse residueVector box_rightInverse
      ⟨projection K, box_kernel_le K hK⟩
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨m,rfl⟩ := projection_surjective K y
    exact ⟨reduceBox d n m, AddMonoidHom.liftOfRightInverse_comp_apply
      (reduceBox d n) residueVector box_rightInverse ⟨projection K, box_kernel_le K hK⟩ m⟩
  have hi : φ.ker.index = n := by
    rw [AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hs).toEquiv,
      ← AddSubgroup.index_eq_card, hK]
  have hm (x : Fin d → Fin n) : x ∈ φ.ker ↔ residueVector x ∈ K :=
    QuotientAddGroup.eq_zero_iff _
  have hc : Nat.card φ.ker =
      (Finset.univ.filter (fun x : Fin d → Fin n => residueVector x ∈ K)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [hm]
  have h := φ.ker.card_mul_index
  rw [hc, hi, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact h

end
end TongWorld.RecordQuotient
