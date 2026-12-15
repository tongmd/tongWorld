import TongWorld.PlaneMinimum
import TongWorld.SupportedClasses

/-! # All denominator residue classes on an elementary abelian group of order p² -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

def planeExponent (p m L r : ℕ) : ℕ :=
  if p ∣ m ∧ ¬ Nat.gcd (p^2) L ∣ r then p^2 else p^2-1

variable {p m L : ℕ} [Fact p.Prime]

theorem plane_class_bounds (hm : 2 ≤ m) (hL : 0 < L) (r : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum (fun i j : PrimePlane p => i+j) m L r ε:ℝ)*ε^planeExponent p m L r ∧
      (classMinimum (fun i j : PrimePlane p => i+j) m L r ε:ℝ)*ε^planeExponent p m L r ≤ b := by
  unfold planeExponent
  split
  next h => exact plane_missing_bounds hm hL h.1 h.2
  next h =>
    have hn : 2 ≤ Fintype.card (PrimePlane p) := by rw [plane_card]; exact plane_size
    have hr : Nat.gcd (supportedOrder (Fintype.card (PrimePlane p)) m) L ∣ r := by
      rw [plane_card,supported_prime_square Fact.out]
      split
      next hpm => exact of_not_not fun hbad => h ⟨hpm,hbad⟩
      next => simp
    simpa only [plane_card] using record_supported_bounds (0 : PrimePlane p)
      (addition_reach _) (addition_exact _) hn hm hL hr

theorem plane_class_limit (hm : 2 ≤ m) (hL : 0 < L) (r : ℕ) :
    Tendsto (fun ε : ℝ =>
      Real.log (classMinimum (fun i j : PrimePlane p => i+j) m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (planeExponent p m L r:ℝ)) := by
  obtain ⟨_,_,ha,hb,h⟩ := plane_class_bounds (p := p) hm hL r
  exact denominator_exponent (D := classMinimum (fun i j : PrimePlane p => i+j) m L r) ha hb h

end TongWorld.ArithmeticCuts
