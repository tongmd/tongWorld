import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coordinate weights and denominator size for the rank deficit -/

namespace TongWorld.ArithmeticCuts

/-- Put the entire extra multiplier on one nontrivial coordinate.
Its contribution to the divisibility condition is exactly md times
the square of the old weight times q. -/
theorem deficit_weights {J : Type*} [Fintype J] [DecidableEq J] (b : J → ℕ)
    (hb : ∀ j, 0 < b j) {m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ ∏ j, b j) (q : ℕ) :
    let n := ∏ j, b j
    let d := n*(1+m*n*q)
    ∃ D : J → ℕ, (∏ j, D j) = d ∧ (∀ j, b j = 1 → D j = 1) ∧
      ∀ j, ((m*d:ℕ):ℤ) ∣ ((D j:ℤ)-b j)*D j := by
  intro n d
  have hex : ∃ k, m < m*b k := by
    by_contra! h
    have hone (j) : b j = 1 := by
      apply le_antisymm _ (hb j)
      exact Nat.le_of_mul_le_mul_left (by simpa using h j) (by omega : 0 < m)
    simp [hone] at hn
  obtain ⟨k,hk⟩ := hex
  let D (j) := b j * if j = k then 1+m*n*q else 1
  refine ⟨D,?_,?_,?_⟩
  · simp only [D,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true]
    rfl
  · intro j hj
    have hne : j ≠ k := fun h => by subst j; simp [hj] at hk
    simp [D,hne,hj]
  · intro j
    by_cases h : j = k
    · subst j
      refine ⟨(b k:ℤ)^2*q,?_⟩
      simp only [D,if_true,d,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    simp [D,h]

/-- Round up along the progression. The cost above the target is at
most a fixed additive constant in the denominator. -/
theorem deficit_scale {m n L : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hL : 0 < L)
    {ε : ℝ} (he : 0 < ε) :
    ∃ q : ℕ, let d := n*(1+m*n*(L*q))
             (n:ℝ) ≤ ((d:ℝ)*ε)^2 ∧ (d:ℝ)*ε ≤ Real.sqrt n + (n+(m:ℝ)*n^2*L)*ε := by
  let A := (m:ℝ)*n^2*L
  have hp : 0 < A*ε := by unfold A; positivity
  let q := ⌈Real.sqrt n/(A*ε)⌉₊
  have hlo : Real.sqrt n ≤ (q:ℝ)*(A*ε) := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hhi := mul_lt_mul_of_pos_right (show (q:ℝ) < Real.sqrt n/(A*ε)+1 from
    Nat.ceil_lt_add_one (by positivity)) hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hhi
  refine ⟨q,?_⟩
  have heq : (↑(n*(1+m*n*(L*q)):ℕ):ℝ)*ε = n*ε + (q:ℝ)*(A*ε) := by
    unfold A
    push_cast
    ring
  dsimp only
  rw [heq]
  constructor
  · have hl := hlo.trans (le_add_of_nonneg_left (show 0 ≤ (n:ℝ)*ε by positivity))
    exact (Real.sq_sqrt (Nat.cast_nonneg n)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2)
  · change _ ≤ Real.sqrt n + ((n:ℝ)+A)*ε
    linarith only [hhi]

end TongWorld.ArithmeticCuts
