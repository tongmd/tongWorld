import TongWorld.MergePrecision
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination

/-! # Removing a denominator factor at a fixed precision cost -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [Fintype I] [DecidableEq I] {D : I → I → I}

/-- Multiplying the product by c removes every factor u of c from its grid.
The integer correction absorbs the change in the target because c is one modulo m. -/
theorem grid_strip {m u d c : ℕ} {ε : ℝ} (hc : 0 < c) (hu : u ∣ c)
    (hr : c ≡ 1 [MOD m]) (hf : MergeFeasible D m (u*d) (ε/(c:ℝ))) :
    MergeFeasible D m d ε := by
  obtain ⟨hud,a,b,w,A,G,E,ha,hg,hE⟩ := hf
  have hd : 0 < d := Nat.pos_of_mul_pos_left hud
  obtain ⟨q,hq⟩ := hu
  obtain ⟨s,hs⟩ := hr.symm.dvd
  have hs' : (c:ℝ)-1 = (m:ℝ)*s := by exact_mod_cast hs
  refine ⟨hd,fun i => (c:ℝ)*a i,b,w,fun i j k => (q:ℤ)*A i j k,
    fun i j k => (c:ℤ)*G i j k - s*(if D i j = k then 1 else 0),
    fun i j k => (c:ℝ)*E i j k,?_,?_,?_⟩
  · intro i j k
    rw [mul_assoc (c:ℝ),mul_assoc (c:ℝ),ha,← mul_div_assoc,
      div_eq_div_iff (by positivity) (by positivity),hq]
    push_cast
    ring
  · intro i j k
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ite,Int.cast_one,Int.cast_zero]
    linear_combination (c:ℝ) * (hg i j k) + (if D i j = k then (1:ℝ) else 0) * hs'
  · simp only [mul_pow,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hE (sq_nonneg (c:ℝ))).trans_eq ?_
    rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ (by positivity)]

/-- A factor coprime to the modulus admits a positive stripping multiplier. -/
theorem strip_multiplier {m u : ℕ} (hm : 2 ≤ m) (hu : Nat.Coprime u m) :
    ∃ c : ℕ, 0 < c ∧ u ∣ c ∧ c ≡ 1 [MOD m] := by
  obtain ⟨c,hc,hr⟩ := Nat.chineseRemainder hu 0 1
  refine ⟨c,?_,Nat.modEq_zero_iff_dvd.mp hc,hr⟩
  by_contra! h
  have heq := hr.eq_of_lt_of_lt (by omega) hm
  omega

/-- A solution at a multiple of the modulus works at the original modulus. -/
theorem grid_reduce_modulus {m p d : ℕ} {ε : ℝ} (hp : p ∣ m) (hf : MergeFeasible D m d ε) :
    MergeFeasible D p d ε := by
  obtain ⟨u,rfl⟩ := hp
  obtain ⟨hd,a,b,w,A,G,E,ha,hg,hE⟩ := hf
  refine ⟨hd,a,b,w,A,fun i j k => (u:ℤ)*G i j k,E,ha,?_,hE⟩
  intro i j k
  simpa only [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc] using hg i j k

end TongWorld.ArithmeticCuts
