import TongWorld.TorsionUpper
import TongWorld.TorsionClasses

/-! # Denominator exponents for all finite abelian tables and all residue classes -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I] {m L : ℕ}

/-- For an arbitrary period, the whole dependence on the group law enters
through the size of the kernel of multiplication by m. -/
theorem torsion_class_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) (hL : 0 < L) (r : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum (fun i j : I => i+j) m L r ε:ℝ)*ε^torsionExponent I m L r ∧
      (classMinimum (fun i j : I => i+j) m L r ε:ℝ)*ε^torsionExponent I m L r ≤ b :=
  torsion_class_of_witness I hn hm hL (torsion_class_witness I hm hL) r

theorem torsion_class_limit (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) (hL : 0 < L) (r : ℕ) :
    Tendsto (fun ε : ℝ =>
      Real.log (classMinimum (fun i j : I => i+j) m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (torsionExponent I m L r:ℝ)) := by
  obtain ⟨_,_,ha,hb,h⟩ := torsion_class_bounds I hn hm hL r
  exact denominator_exponent (D := classMinimum (fun i j : I => i+j) m L r) ha hb h

section Endpoint
variable {X H : Type*} [Fintype X] [DecidableEq X] [Group H] [MulAction H X]
    (o : X) (D : X → X → X)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)

/-- The torsion is computed in the group of reachable records. -/
theorem record_torsion_limit (hn : 2 ≤ Fintype.card X) (hm : 2 ≤ m) (hL : 0 < L) (r : ℕ) :
    letI := RecordMerge.recordGroup o D ht hD
    Tendsto (fun ε : ℝ => Real.log (classMinimum D m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (torsionExponent X m L r:ℝ)) := by
  letI := RecordMerge.recordGroup o D ht hD
  exact torsion_class_limit X hn hm hL r

end Endpoint
end TongWorld.ArithmeticCuts
