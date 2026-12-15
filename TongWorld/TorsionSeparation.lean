import TongWorld.GridReconstruction
import TongWorld.ExponentRatio

/-! # Every pair of distinct finite abelian group types has a separating class -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable (I K : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    [Fintype K] [DecidableEq K] [AddCommGroup K]

/-- A quantitative separation between the two feasible grid minima. -/
def GridSeparation (m L r : ℕ) : Prop :=
  let A := classMinimum (fun i j : I => i+j) m L r
  let B := classMinimum (fun i j : K => i+j) m L r
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
    a ≤ ((B ε:ℝ)/(A ε:ℝ))*ε ∧ ((B ε:ℝ)/(A ε:ℝ))*ε ≤ b) ∧
    Tendsto (fun ε : ℝ => (B ε:ℝ)/(A ε:ℝ)) (𝓝[>] 0) atTop

theorem torsion_ratio {m L r : ℕ} (hn : 2 ≤ Fintype.card I)
    (h : Fintype.card I = Fintype.card K) (hm : 2 ≤ m) (hL : 0 < L)
    (hI : Nat.gcd (torsionSize I m) L ∣ r) (hK : ¬ Nat.gcd (torsionSize K m) L ∣ r) :
    GridSeparation I K m L r := by
  have ha := torsion_class_bounds I hn hm hL r
  have hb := torsion_class_bounds K (by omega) hm hL r
  rw [torsionExponent,if_pos hI] at ha
  rw [torsionExponent,if_neg hK,← h] at hb
  have hpos : 0 < Fintype.card I := by omega
  exact ⟨exponent_ratio_bounds hpos ha hb,exponent_ratio_top hpos ha hb⟩

/-- Take the period equal to the common order. A modulus dividing that
order and a proper divisor as residue always suffice. -/
theorem nonisomorphic_separation (hn : 2 ≤ Fintype.card I)
    (h : Fintype.card I = Fintype.card K) (hne : ¬ Nonempty (I ≃+ K)) :
    ∃ m r : ℕ, 2 ≤ m ∧ m ∣ Fintype.card I ∧ r ∣ Fintype.card I ∧ r < Fintype.card I ∧
      (GridSeparation I K m (Fintype.card I) r ∨ GridSeparation K I m (Fintype.card I) r) := by
  have hd := mt (finite_proper_profile_iff I K h).mp hne
  push_neg at hd
  obtain ⟨m,hm,hmd,r,hr,hrn,hdiff⟩ := hd
  refine ⟨m,r,hm,hmd,hr,hrn,?_⟩
  by_cases hI : Nat.gcd (torsionSize I m) (Fintype.card I) ∣ r
  · left
    apply torsion_ratio I K hn h hm (by omega) hI
    intro hK
    exact hdiff (by rw [torsionExponent,torsionExponent,if_pos hI,if_pos hK,h])
  · right
    refine torsion_ratio K I (by omega) h.symm hm (by omega) ?_ hI
    by_contra hK
    exact hdiff (by rw [torsionExponent,torsionExponent,if_neg hI,if_neg hK,h])

end TongWorld.ArithmeticCuts
