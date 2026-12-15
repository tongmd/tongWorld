import TongWorld.UniformReconstruction
import TongWorld.FiniteEnergy

/-! # Finite integer reconstruction at reciprocal tolerances -/

namespace TongWorld.ArithmeticCuts
open Filter

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Enumerate grids below the strict cutoff and test a finite congruence
problem on each. This definition uses only the supplied table. -/
def gridBit (D : I → I → I) (m L r t : ℕ) : Bool :=
  decide (∃ d : Fin (t^Fintype.card I), 0 < d.val ∧ d.val % L = r % L ∧
    2*d.val*(Fintype.card I ^ 2)^Fintype.card I < t^Fintype.card I ∧
    finiteGridEnergy D m d.val t)

theorem grid_bit_iff (D : I → I → I) {m L r t : ℕ} (hm : 0 < m) (ht : 0 < t) :
    gridBit D m L r t = true ↔ lowGrid D m L r (1/(t:ℝ)) := by
  have he (d : ℕ) :
      2*(d:ℝ)*((Fintype.card I:ℝ)^2*(1/(t:ℝ)))^Fintype.card I < 1 ↔
        2*d*(Fintype.card I ^ 2)^Fintype.card I < t^Fintype.card I := by
    rw [mul_one_div,div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast Iff.rfl
  rw [gridBit,decide_eq_true_eq]
  constructor
  · rintro ⟨d,hd,hr,hs,hf⟩
    exact ⟨d.val,(grid_energy_iff D hd ht).mpr ((finite_energy_iff D hm hd).mpr hf),
      hr,(he d.val).mpr hs⟩
  · rintro ⟨d,hf,hr,hs⟩
    have hd := hf.1
    have hl := (he d).mp hs
    have hpos : 0 < (Fintype.card I ^ 2)^Fintype.card I := by
      cases Fintype.card I with
      | zero => simp
      | succ n => positivity
    have hh : d < t^Fintype.card I := lt_of_le_of_lt
      ((Nat.le_mul_of_pos_left d (by decide : 0 < 2)).trans
        (Nat.le_mul_of_pos_right _ hpos)) hl
    exact ⟨⟨d,hh⟩,hd,hr,hl,(finite_energy_iff D hm hd).mp ((grid_energy_iff D hd ht).mp hf)⟩

/-- Compare the finitely many bits at divisors of N on the two tables. -/
def compareGrids (D : I → I → I) (E : K → K → K) (N t : ℕ) : Bool :=
  decide (∀ m r : Fin (N+1), 2 ≤ m.val → m.val ∣ N → r.val ∣ N → r.val < N →
    gridBit D m.val N r.val t = gridBit E m.val N r.val t)

theorem compare_grids_iff (D : I → I → I) (E : K → K → K) {N t : ℕ}
    (hN : 0 < N) (ht : 0 < t) :
    compareGrids D E N t = true ↔ sameGridTests D E N (1/(t:ℝ)) := by
  rw [compareGrids,decide_eq_true_eq]
  have he (m r : ℕ) (hm : 2 ≤ m) :
      gridBit D m N r t = gridBit E m N r t ↔
      (lowGrid D m N r (1/(t:ℝ)) ↔ lowGrid E m N r (1/(t:ℝ))) := by
    rw [← grid_bit_iff D (by omega : 0 < m) ht,← grid_bit_iff E (by omega : 0 < m) ht]
    exact Bool.eq_iff_iff
  constructor
  · intro h m hm hd r hr hl
    exact (he m r hm).mp (h ⟨m,Nat.lt_succ_of_le (Nat.le_of_dvd hN hd)⟩
      ⟨r,by omega⟩ hm hd hr hl)
  · intro h m r hm hd hr hl
    exact (he m.val r.val hm).mpr (h m.val hm hd r.val hr hl)

variable (I K)

/-- For all sufficiently large integers t the same finite computation
works simultaneously for every abelian law on the two fixed sets. -/
theorem finite_grid_reconstruction (hn : 2 ≤ Fintype.card I)
    (h : Fintype.card I = Fintype.card K) :
    ∀ᶠ t : ℕ in atTop, ∀ (_ : AddCommGroup I) (_ : AddCommGroup K),
      compareGrids (fun i j : I => i+j) (fun i j : K => i+j) (Fintype.card I) t = true ↔
        Nonempty (I ≃+ K) := by
  filter_upwards [reciprocal_reconstruction I K hn h,eventually_gt_atTop 0] with t hr ht
  intro gi gk
  exact (compare_grids_iff _ _ (by omega : 0 < Fintype.card I) ht).trans (hr gi gk)

end TongWorld.ArithmeticCuts
