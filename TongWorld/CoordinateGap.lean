import TongWorld.RootExample
import TongWorld.RootWindow
import TongWorld.SlotPacking
import TongWorld.ThreeLevels

/-! # All mode ranks versus all bipartition ranks on one diagonal tensor -/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

abbrev CoordinateSites (K : ℕ) := Option (Fin (K-1))

abbrev CoordinateLabels (K : ℕ) := SlotLabels (CoordinateSites K) 1

def coordinateTensor (K : ℕ) :
    Entries (fun _ : CoordinateSites K => CoordinateLabels K) → ℝ :=
  supportTensor (manyDiagonalWords (CoordinateLabels K) (Fin (K-1)))

/-- Bound the ranks of all K one-coordinate unfoldings of the same output. -/
def coordinateConstraints (K R : ℕ)
    (Z : Entries (fun _ : CoordinateSites K => CoordinateLabels K) → ℝ) : Prop :=
  ∀ j : CoordinateSites K, (tabulate (· = j) Z).rank ≤ R

/-- The two exact minima hold throughout the interval allowed by
the mode count and the number of independent bipartitions. -/
theorem coordinate_window_gap {p d K : ℕ}
    (hp : Nat.Prime p) (hd : 5 ≤ d) (hhalf : 2*d ≤ p) (hroot : (p:ℤ) ∣ (d:ℤ)^2+1)
    (hk : 3 ≤ K) (hk' : 2*K < d^2)
    (hall : (p/2)^2 ≤ 2*(2^(K-1)-1)) (restrict : Bool) :
    let T := coordinateTensor K
    let ε := rootTolerance d
    let a := manyBudget p 1 (3*K) ε
    let R := 3*K-1
    0 < ε ∧ tensorMinimum T (coordinateConstraints K R) p ε restrict = d ∧
      p/2 < a ∧ tensorMinimum T (CPBound R) p ε restrict = a ∧
      tensorMinimum T (EveryCut R) p ε restrict = a := by
  let L := Fin (K-1)
  let J := CoordinateSites K
  let I := CoordinateLabels K
  let f := Function.Embedding.refl J
  let R := 3*K-1
  haveI : Nonempty L := ⟨⟨0,by omega⟩⟩
  have hl : 2 ≤ Fintype.card L := by simp only [L,Fintype.card_fin]; omega
  have hj : Fintype.card J = K := by
    simp only [J,CoordinateSites,Fintype.card_option,Fintype.card_fin]; omega
  have hn : Fintype.card I = 3*K := by
    simp only [I,CoordinateLabels,SlotLabels,Fintype.card_prod,Fintype.card_fin]
    rw [show Fintype.card (CoordinateSites K) = K from hj]; ring
  have hr : Fintype.card I = 1+R := by unfold R; omega
  have hk0 : 0 < K := by omega
  have hscale := root_scale hd hk0 hk' hhalf
  have hmat := three_quadratic (m := p) (by omega : 0 < d) hscale.2.1
    (Or.inr (Or.inr (Or.inr (Or.inr hroot))))
  have hf := pack_groups_feasible f 1 (R := R) (by rw [hj,mul_one]; omega) hmat
  refine ⟨hscale.1,?_,root_all_cuts L hn hr hp (by omega) hd hhalf hk0 hk'
    (by simpa only [L,Fintype.card_fin] using hall) restrict⟩
  obtain ⟨hpos,B,G,Z,E,hz,ha,h,hE⟩ := hf
  refine root_minimum_general (manyDiagonalWords I L) (groupCut f) (group_family_separates I f)
    (group_family_independent I f hl) (by rw [hj,hn]) hr hp hd hhalf
    (by omega) (by rw [hj]; exact hk')
    (coordinateConstraints K R) (fun _ h j => rank_bound_inst (h j)) ?_ restrict
  exact ⟨hpos,B,G,Z,E,fun j => rank_bound_inst (hz j),ha,h,hE⟩

/-- The near-threshold choice of the number of modes. -/
theorem coordinate_gap {p d K : ℕ}
    (hp : Nat.Prime p) (hd : 5 ≤ d) (hhalf : 2*d ≤ p) (hroot : (p:ℤ) ∣ (d:ℤ)^2+1)
    (hk : 3 ≤ K) (hk' : 2*K < d^2) (_hprev : (d-1)^2 ≤ 2*K)
    (hall : (p/2)^2 ≤ 2*(2^(K-1)-1)) (restrict : Bool) :
    let T := coordinateTensor K
    let ε := rootTolerance d
    let a := manyBudget p 1 (3*K) ε
    let R := 3*K-1
    0 < ε ∧ tensorMinimum T (coordinateConstraints K R) p ε restrict = d ∧
      p/2 < a ∧ tensorMinimum T (CPBound R) p ε restrict = a ∧
      tensorMinimum T (EveryCut R) p ε restrict = a :=
  coordinate_window_gap hp hd hhalf hroot hk hk' hall restrict

/-- For arbitrarily large denominators, imposing all cuts costs arbitrarily
many additional denominator units. The same instance works with and without
a coprimality condition, and CP rank attains the all-cut minimum. -/
theorem unbounded_coordinate_gap (M N : ℕ) :
    ∃ p d K : ℕ, Nat.Prime p ∧ N < d ∧ 3 ≤ K ∧ ∀ restrict : Bool,
      let T := coordinateTensor K
      let ε := rootTolerance d
      let a := manyBudget p 1 (3*K) ε
      let R := 3*K-1
      0 < ε ∧ tensorMinimum T (coordinateConstraints K R) p ε restrict = d ∧
        d+M < a ∧ tensorMinimum T (CPBound R) p ε restrict = a ∧
        tensorMinimum T (EveryCut R) p ε restrict = a := by
  obtain ⟨p,d,K,hp,_,hd,hN,hhalf,hroot,hk,hk',hprev,hall⟩ := root_window_all M N
  refine ⟨p,d,K,hp,hN,hk,fun r => ?_⟩
  obtain ⟨he,hm,ha,hu⟩ := coordinate_gap hp hd (by omega) hroot hk hk' hprev hall r
  exact ⟨he,hm,lt_of_le_of_lt (by omega) ha,hu⟩

/-- Twelve modes on 36 labels at modulus thirteen and rank thirty-five. -/
theorem coordinate_example (restrict : Bool) :
    let T := coordinateTensor 12
    let ε := rootTolerance 5
    tensorMinimum T (coordinateConstraints 12 35) 13 ε restrict = 5 ∧
      tensorMinimum T (CPBound 35) 13 ε restrict = 7 ∧
      tensorMinimum T (EveryCut 35) 13 ε restrict = 7 := by
  have h := coordinate_gap (p := 13) (d := 5) (K := 12) (by decide) le_rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) restrict
  exact ⟨h.2.1,h.2.2.2.1.trans example_budget,h.2.2.2.2.trans example_budget⟩

end TongWorld.ArithmeticCuts
end
