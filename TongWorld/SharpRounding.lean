import TongWorld.SplitMinimum
import TongWorld.SplitScale
import TongWorld.SplitUpper

/-! # Optimality of the uniform two-cut rounding constant

All the examples have three labels, three copies, and a rank budget of two.
The denominator is coprime to the modulus. The same example works for
both rank constraints and both denominator conventions.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open Filter Topology
open scoped Classical

theorem split_example (n : ℕ) (restrict : Bool) :
    let d := splitDen n
    let m := splitMod n
    let ε := splitTolerance d
    let T := supportTensor (diagonalWords (Fin 3))
    tensorMinimum T (CPBound 2) m ε restrict = d ∧
      tensorMinimum T (EveryCut 2) m ε restrict = d ∧
      d < roundedBudget m 1 3 ε false := by
  obtain ⟨hm,hd,hpq,hpd,hqd,hp1,hq1,hl,hh⟩ := split_parameters n
  have ht := split_tolerance_scale hd
  have hcop : Nat.Coprime (splitDen n) (splitMod n) := (Nat.coprime_mul_iff_left.mpr ⟨hpd,hqd⟩).symm
  have h := split_upper (diagonalWords (Fin 3)) (Fintype.card_fin _)
    (by omega : 0 < 2*n+17) (by omega : 0 < 2*n+15) hd hpq hpd hqd hp1 hq1 ht.2.2.symm.le
  exact split_minimum hm hd hcop hl hh h restrict

/-- Any smaller proposed uniform constant fails, even for the three-way
diagonal, with fixed support size and with coprimality required. -/
theorem two_cut_threshold_sharp {c : ℝ} (hc : c < 3 / Real.sqrt 2) :
    ∃ (m : ℕ) (ε : ℝ), 2 ≤ m ∧ 0 < ε ∧ c * m < Real.sqrt (1/3) / ε ∧
      ∀ restrict : Bool,
        let T := supportTensor (diagonalWords (Fin 3))
        tensorMinimum T (CPBound 2) m ε restrict < roundedBudget m 1 3 ε false ∧
          tensorMinimum T (EveryCut 2) m ε restrict < roundedBudget m 1 3 ε false := by
  obtain ⟨n,hn⟩ := (split_scale_limit.eventually (lt_mem_nhds hc)).exists
  obtain ⟨hm,hd,_⟩ := split_parameters n
  obtain ⟨he,hu,_⟩ := split_tolerance_scale hd
  refine ⟨splitMod n,splitTolerance (splitDen n),hm,he,?_,?_⟩
  · rw [hu]
    exact (lt_div_iff₀ (by positivity : (0:ℝ) < splitMod n)).mp hn
  · intro restrict
    obtain ⟨h1,h2,h3⟩ := split_example n restrict
    exact ⟨h1.trans_lt h3,h2.trans_lt h3⟩

/-- The exact cutoff for a uniform statement can already be read off from
one fixed three-by-three-by-three tensor. -/
theorem diagonal_threshold_iff (c : ℝ) (restrict : Bool) :
    (∀ (m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → c * m ≤ Real.sqrt (1/3) / ε →
      let T := supportTensor (diagonalWords (Fin 3))
      tensorMinimum T (CPBound 2) m ε restrict = roundedBudget m 1 3 ε false ∧
        tensorMinimum T (EveryCut 2) m ε restrict = roundedBudget m 1 3 ε false) ↔
      3 / Real.sqrt 2 ≤ c := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hc
    obtain ⟨m,ε,hm,he,hu,hh⟩ := two_cut_threshold_sharp hc
    exact (hh restrict).1.ne (h m ε hm he hu.le).1
  intro hc m ε hm he hu
  have ht : 3 * (m:ℝ) / Real.sqrt 2 ≤ Real.sqrt (((1:ℕ):ℝ)/Fintype.card (Fin 3)) / ε := by
    rw [Fintype.card_fin,Nat.cast_one,Nat.cast_ofNat,mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m)).trans hu
  have hi : IndependentBlock (diagonalWords (Fin 3)) (· = 0) (· = 1) :=
    ⟨diagonal_separates _ 1,diagonal_splice _⟩
  have h := two_cut_exact_rounding (ε := ε) (diagonalWords (Fin 3)) _ _ (diagonal_separates _ 0)
    hi (by decide : Fintype.card (Fin 3) = 1+2) hm (by decide) (by decide)
  refine ⟨h (CPBound 2) (fun _ h => h) (fun _ h => cp_every_cut h _) (fun _ h => cp_every_cut h _)
    he ht restrict, h (EveryCut 2) (fun _ h => cp_every_cut h) (fun _ h => h _) (fun _ h => h _) he ht restrict⟩

end TongWorld.ArithmeticCuts
end
