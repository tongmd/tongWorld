import TongWorld.LatticeWalkAsymptotics
import TongWorld.OrbitalDynamics

/-! # Joint dimension criterion from an actual walk and actual orbital curvature -/
namespace TongWorld
open LatticeWalk

/-- The Green return series of the actual simple nearest-neighbor lattice walk
is summable exactly above dimension two. Both directions use derived kernel
estimates; no power-law return assumption is supplied. -/
theorem lattice_return_summable_iff (d : ℕ) (hd : 0 < d) :
    Summable (fun n : ℕ => uniformWordReturnProbability d n 0) ↔ 3 ≤ d := by
  constructor
  · intro hsum
    by_contra hdim
    have hd2 : d ≤ 2 := by omega
    obtain ⟨c,C,hc,_,hbound⟩ := lattice_return_probability_two_sided d hd
    have heven : Summable (fun n : ℕ => uniformWordReturnProbability d (2*n) 0) :=
      hsum.comp_injective (fun a b h => by omega)
    have ht : Summable (fun n : ℕ => uniformWordReturnProbability d (2*(n+1)) 0) :=
      (summable_nat_add_iff (f := fun n : ℕ => uniformWordReturnProbability d (2*n) 0) 1).mpr heven
    have hdiv : Summable (fun n : ℕ => c/((n+1 : ℕ) : ℝ)) := by
      apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ht
      have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
      have hs : 0 < Real.sqrt ((n+1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn
      have hs1 : 1 ≤ Real.sqrt ((n+1 : ℕ) : ℝ) := by
        exact (Real.sqrt_le_sqrt (show (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))).trans_eq' Real.sqrt_one.symm
      have hpow : Real.sqrt ((n+1 : ℕ) : ℝ)^d ≤ ((n+1 : ℕ) : ℝ) := by
        calc
          _ ≤ Real.sqrt ((n+1 : ℕ) : ℝ)^2 := pow_le_pow_right₀ hs1 hd2
          _ = _ := Real.sq_sqrt hn.le
      exact (div_le_div_of_nonneg_left hc.le (pow_pos hs d) hpow).trans (hbound (n+1) (by omega)).1
    have hh : Summable (fun n : ℕ => 1/((n+1 : ℕ) : ℝ)) := by
      convert hdiv.mul_left c⁻¹ using 1
      ext n
      field_simp [hc.ne']
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ => 1/(n : ℝ)) 1).mp hh)
  · exact fun hd3 => high_dimensional_visits_summable d hd3 0

/-- Actual summable walk returns together with positive actual second
variation at a stationary inverse-power orbit select dimension three. -/
theorem lattice_transience_and_orbital_stability_dimension
    (d : ℕ) (hd : 0 < d) (m k L r : ℝ) (hr : 0 < r) (hk : 0 < k)
    (hstationary : deriv (radialPotential m k L d) r = 0)
    (hwalk : Summable (fun n : ℕ => uniformWordReturnProbability d n 0))
    (hstable : 0 < deriv (deriv (radialPotential m k L d)) r) : d = 3 := by
  have hd3 := (lattice_return_summable_iff d hd).mp hwalk
  have hdR : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
  have hlt := (stationary_orbit_curvature_positive_iff m k L d r hk hdR hr hstationary).mp hstable
  have hd4 : d < 4 := by exact_mod_cast hlt
  omega

end TongWorld
