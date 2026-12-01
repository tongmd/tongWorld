/-
Copyright 2026 Ahmed Bou-Rabee.
Adapted from Lattice-Probability, revision 6dae8322ce1ae5750cac7058fd58bc3afb20d932.
Apache-2.0: see TongWorld/ThirdParty/LatticeProbability-LICENSE and NOTICE.
Changes: combine the 13-module dependency closure of SRWSup, isolate the
namespace, port to Lean/mathlib 4.19.0, and privatize auxiliary theorems.
The exact original files and hashes are in LatticeProbability-source.json.
-/
import Mathlib

/- Original module: LatticeProb/Lattice/Site.lean -/
/-
The lattice `ℤ^d`: sites, unit vectors, the nearest-neighbour graph, and the
simple random walk operator.  Shared by every formalization in this library.

How the objects are modelled:

- A site is `Fin d → ℤ`.  Two sites are neighbours when they differ by a unit
  vector; the graph is `lattice d`.
- `nbrSum u x` is the sum of `u` over the `2d` neighbours of `x`, counted with
  multiplicity in the direction `i`, so that `d = 0` is not special-cased.
- `walkOp` is the transition operator of simple random walk,
  `(P u)(x) = (1/2d) ∑_{y ∼ x} u(y)`.
-/

namespace TongWorld.LatticeWalk

/-- A site of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The unit vector in direction `i`. -/
def unit {d : ℕ} (i : Fin d) : Site d := Pi.single i 1

private theorem unit_ne_zero {d : ℕ} (i : Fin d) : unit i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [unit, Pi.single_eq_same] at this

/-- The nearest-neighbour lattice on `ℤ^d`. -/
def lattice (d : ℕ) : SimpleGraph (Site d) where
  Adj x y := ∃ i : Fin d, y = x + unit i ∨ x = y + unit i
  symm := fun _ _ h => h.imp fun _ hi => hi.symm
  loopless := fun x h => by
    obtain ⟨i, hi | hi⟩ := h
    · exact unit_ne_zero i (by have := congrArg (· - x) hi; simpa using this.symm)
    · exact unit_ne_zero i (by have := congrArg (· - x) hi; simpa using this.symm)

/-- The `2d` neighbours of `x`, as a finset. -/
def nbrFinset {d : ℕ} (x : Site d) : Finset (Site d) :=
  Finset.univ.biUnion fun i : Fin d => {x + unit i, x - unit i}

/-- The sum of `u` over the neighbours of `x`, direction by direction. -/
def nbrSum {d : ℕ} (u : Site d → ℝ) (x : Site d) : ℝ :=
  ∑ i : Fin d, (u (x + unit i) + u (x - unit i))

/-- The simple random walk operator `(P u)(x) = (1/2d) ∑_{y ∼ x} u(y)`. -/
noncomputable def walkOp {d : ℕ} (u : Site d → ℝ) (x : Site d) : ℝ :=
  nbrSum u x / (2 * d)

/-- The sup-norm box `[-r, r]^d`. -/
def box (d : ℕ) (r : ℕ) : Set (Site d) := {x | ∀ i, |x i| ≤ r}

/-- The vertices joined to `x` inside `S`, along edges of the lattice. -/
def componentIn {d : ℕ} (S : Set (Site d)) (x : Site d) : Set (Site d) :=
  {y | ∃ (hx : x ∈ S) (hy : y ∈ S), ((lattice d).induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

/-- `S` contains an infinite nearest-neighbour component. -/
def HasInfiniteComponent {d : ℕ} (S : Set (Site d)) : Prop :=
  ∃ x ∈ S, (componentIn S x).Infinite

end TongWorld.LatticeWalk

/- Original module: LatticeProb/Walk/SimpleRandomWalkKernels/Basic.lean -/
/-
Paths on the lattice: a step is a signed coordinate direction, a path is a word
of steps, and the position after `k` steps is the partial sum of the word.

The `2d` unit steps are named by `Dir d = Fin d × Bool`, a coordinate together
with a sign, rather than by the `2d` sites `± e_i`, so that summing over the
neighbours of a site is a sum over a fixed type and `d = 0` needs no special
case.  `dirVec` sends a direction to the unit vector it names, and
`dirVec_eq_unit` identifies those vectors with the `unit i` of
`TongWorld.LatticeWalk.Lattice.Site`.

A path of length `n` is a word `w : Fin n → Dir d`, read as a walk started at
the origin.  `pos w k` is its position after `k` steps, constant once `k`
reaches `n`; `pathRange w k` is the set of sites visited up to time `k` and
`pathEdges w k` the set of undirected edges crossed.
-/

namespace TongWorld.LatticeWalk

open Finset

/-- A direction: a coordinate together with a sign.  There are `2d` of them. -/
abbrev Dir (d : ℕ) := Fin d × Bool

/-- The unit vector `± e_i` named by a direction. -/
def dirVec {d : ℕ} (a : Dir d) : Site d :=
  fun j => if j = a.1 then (if a.2 then 1 else -1) else 0

/-- The positive directions are the unit vectors of `TongWorld.LatticeWalk.Site`. -/
private theorem dirVec_eq_unit {d : ℕ} (i : Fin d) : dirVec ((i, true) : Dir d) = unit i := by
  funext j
  by_cases h : j = i
  · subst j; simp [dirVec, unit]
  · simp [dirVec, unit, h]

/-- The negative directions are the negated unit vectors. -/
private theorem dirVec_eq_neg_unit {d : ℕ} (i : Fin d) : dirVec ((i, false) : Dir d) = -unit i := by
  funext j
  by_cases h : j = i <;> simp [dirVec, unit, h]

/-- Position after `k` steps of the direction word `w`; the walk starts at the
origin, and `pos` is constant once `k` reaches the length of the word. -/
def pos {d n : ℕ} (w : Fin n → Dir d) (k : ℕ) : Site d :=
  ∑ i : Fin n, if (i : ℕ) < k then dirVec (w i) else 0

/-- The undirected edge crossed by step `i + 1`. -/
def edgeAt {d n : ℕ} (w : Fin n → Dir d) (i : ℕ) : Sym2 (Site d) :=
  s(pos w i, pos w (i + 1))

/-- The set of undirected edges crossed in the first `k` steps; empty at `k = 0`.

The `min k n` matters.  `edgeAt w i` for `i ≥ n` is the degenerate loop
`s(pos w n, pos w n)`, which a path of length `n` never crosses; without the
`min`, the bound `|pathEdges| ≤ d |pathRange|` is false.  For `k ≤ n`, which is
the only range a step rule ever uses, `min k n = k`. -/
def pathEdges {d n : ℕ} (w : Fin n → Dir d) (k : ℕ) : Finset (Sym2 (Site d)) :=
  (range (min k n)).image (edgeAt w)

/-- The set of sites visited up to time `k`. -/
def pathRange {d n : ℕ} (w : Fin n → Dir d) (k : ℕ) : Finset (Site d) :=
  (range (k + 1)).image (pos w)

/-- A sum over the neighbours of `x` in the sense of `TongWorld.LatticeWalk.nbrSum` is a
sum over the `2d` directions. -/
private theorem nbrSum_eq_sum_dir {d : ℕ} (u : Site d → ℝ) (x : Site d) :
    nbrSum u x = ∑ a : Dir d, u (x + dirVec a) := by
  rw [nbrSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, dirVec_eq_unit, dirVec_eq_neg_unit, ← sub_eq_add_neg]

/-- The simple random walk operator averages over the `2d` directions. -/
private theorem walkOp_eq_sum_dir {d : ℕ} (u : Site d → ℝ) (x : Site d) :
    walkOp u x = (∑ a : Dir d, u (x + dirVec a)) / (2 * d) := by
  rw [walkOp, nbrSum_eq_sum_dir]

end TongWorld.LatticeWalk

/- Original module: LatticeProb/Walk/SimpleRandomWalkKernels/SRW.lean -/
/-
The simple random walk kernel on `ℤ^d` and its truncated Green function.

`srwHeat d j` is `P^j(0, ·)`, the law of the walk at time `j` started at the
origin, built as the `j`-th iterate of `TongWorld.LatticeWalk.walkOp` on the indicator of
the origin, and `srwGreen d m = ∑_{j < m} srwHeat d j`.  The lazy walk of
`TongWorld.LatticeWalk/Walk/SimpleRandomWalkKernels/Lazy.lean` is a different operator; the simple walk carries a
parity constraint the lazy one does not, and that constraint is what this file
records first: the kernel vanishes off the ball of radius `j`, and inside it
vanishes unless the `ℓ¹` norm of the site agrees with `j` in parity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TongWorld.LatticeWalk

open Finset

variable {d : ℕ}

/-! ### The `ℓ¹` norm of a site -/

/-- The graph distance from the origin: the `ℓ¹` norm of a site. -/
def graphNorm {d : ℕ} (x : Site d) : ℕ := ∑ i, (x i).natAbs

@[simp] theorem graphNorm_zero : graphNorm (0 : Site d) = 0 := by simp [graphNorm]

private theorem graphNorm_eq_zero_iff {x : Site d} : graphNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have h0 : ∀ j ∈ (univ : Finset (Fin d)), (x j).natAbs = 0 :=
      Finset.sum_eq_zero_iff.mp h
    simpa using Int.natAbs_eq_zero.mp (h0 i (Finset.mem_univ i))
  · rintro rfl; simp

private theorem graphNorm_add_le (x y : Site d) :
    graphNorm (x + y) ≤ graphNorm x + graphNorm y := by
  rw [graphNorm, graphNorm, graphNorm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _

private theorem graphNorm_neg (x : Site d) : graphNorm (-x) = graphNorm x := by
  simp [graphNorm]

@[simp] theorem graphNorm_dirVec (a : Dir d) : graphNorm (dirVec a) = 1 := by
  classical
  rw [graphNorm]
  rw [Finset.sum_eq_single a.1]
  · cases hb : a.2 <;> simp [dirVec, hb]
  · intro i _ hi; simp [dirVec, hi]
  · intro h; exact absurd (Finset.mem_univ a.1) h

private theorem graphNorm_le_succ_of_add_dirVec (x : Site d) (a : Dir d) :
    graphNorm x ≤ graphNorm (x + dirVec a) + 1 := by
  have h := graphNorm_add_le (x + dirVec a) (-dirVec a)
  simpa [graphNorm_neg] using h

/-- An integer and its absolute value agree modulo two. -/
private theorem natAbs_cast_zmod (n : ℤ) : ((n.natAbs : ℕ) : ZMod 2) = (n : ZMod 2) := by
  rcases Int.natAbs_eq n with h | h
  · conv_rhs => rw [h]
    rw [Int.cast_natCast]
  · conv_rhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, CharTwo.neg_eq]

/-- The `ℓ¹` norm and the sum of the coordinates agree in parity. -/
private theorem graphNorm_cast_zmod (x : Site d) :
    ((graphNorm x : ℕ) : ZMod 2) = ((∑ i, x i : ℤ) : ZMod 2) := by
  rw [graphNorm]
  push_cast
  exact Finset.sum_congr rfl fun i _ => natAbs_cast_zmod (x i)

private theorem graphNorm_add_dirVec_zmod (x : Site d) (a : Dir d) :
    ((graphNorm (x + dirVec a) : ℕ) : ZMod 2) = ((graphNorm x : ℕ) : ZMod 2) + 1 := by
  classical
  rw [graphNorm_cast_zmod, graphNorm_cast_zmod]
  have hsum : (∑ i, (x + dirVec a) i) = (∑ i, x i) + (∑ i, dirVec a i) := by
    simp [Finset.sum_add_distrib]
  have hd : (∑ i, dirVec a i) = if a.2 then (1 : ℤ) else -1 := by
    rw [Finset.sum_eq_single a.1]
    · cases hb : a.2 <;> simp [dirVec, hb]
    · intro i _ hi; simp [dirVec, hi]
    · intro h; exact absurd (Finset.mem_univ a.1) h
  rw [hsum, hd]
  cases hb : a.2
  · rw [if_neg (by simp)]
    push_cast
    rw [CharTwo.neg_eq]
  · rw [if_pos (by simp)]
    push_cast
    ring

/-! ### The kernel -/

/-- `P^j(0, x)`, the `j`-step transition probability of the simple random walk
started at the origin. -/
noncomputable def srwHeat (d : ℕ) : ℕ → Site d → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | j + 1 => fun x => walkOp (srwHeat d j) x

/-- The truncated Green function `g_m(x) = ∑_{j < m} P^j(0, x)`. -/
noncomputable def srwGreen (d : ℕ) (m : ℕ) (x : Site d) : ℝ :=
  ∑ j ∈ Finset.range m, srwHeat d j x

@[simp] theorem srwHeat_zero (x : Site d) :
    srwHeat d 0 x = if x = 0 then 1 else 0 := rfl

@[simp] theorem srwHeat_succ (j : ℕ) (x : Site d) :
    srwHeat d (j + 1) x = walkOp (srwHeat d j) x := rfl

theorem srwHeat_succ_eq_sum_dir (j : ℕ) (x : Site d) :
    srwHeat d (j + 1) x = (∑ a : Dir d, srwHeat d j (x + dirVec a)) / (2 * d) := by
  rw [srwHeat_succ, walkOp_eq_sum_dir]

@[simp] theorem srwGreen_zero (x : Site d) : srwGreen d 0 x = 0 := by simp [srwGreen]

private theorem srwGreen_succ (m : ℕ) (x : Site d) :
    srwGreen d (m + 1) x = srwGreen d m x + srwHeat d m x := by
  rw [srwGreen, srwGreen, Finset.sum_range_succ]

theorem srwHeat_nonneg (j : ℕ) (x : Site d) : 0 ≤ srwHeat d j x := by
  induction j generalizing x with
  | zero => by_cases h : x = 0 <;> simp [h]
  | succ j ih =>
      rw [srwHeat_succ_eq_sum_dir]
      exact div_nonneg (Finset.sum_nonneg fun a _ => ih _) (by positivity)

private theorem srwGreen_nonneg (m : ℕ) (x : Site d) : 0 ≤ srwGreen d m x :=
  Finset.sum_nonneg fun j _ => srwHeat_nonneg j x

/-- The kernel vanishes outside the ball of radius `j`. -/
theorem srwHeat_eq_zero_of_lt {j : ℕ} {x : Site d} (h : j < graphNorm x) :
    srwHeat d j x = 0 := by
  induction j generalizing x with
  | zero =>
      have hx : x ≠ 0 := fun hx => by simp [hx] at h
      simp [hx]
  | succ j ih =>
      rw [srwHeat_succ_eq_sum_dir]
      have : ∀ a : Dir d, srwHeat d j (x + dirVec a) = 0 := by
        intro a
        refine ih ?_
        have := graphNorm_le_succ_of_add_dirVec x a
        omega
      simp [this]

/-- Inside the ball the kernel still vanishes unless the parity of the `ℓ¹`
norm agrees with the parity of the time. -/
private theorem srwHeat_eq_zero_of_parity {j : ℕ} {x : Site d}
    (h : ((graphNorm x : ℕ) : ZMod 2) ≠ ((j : ℕ) : ZMod 2)) : srwHeat d j x = 0 := by
  induction j generalizing x with
  | zero =>
      have hx : x ≠ 0 := by
        rintro rfl
        exact h (by simp)
      simp [hx]
  | succ j ih =>
      rw [srwHeat_succ_eq_sum_dir]
      have : ∀ a : Dir d, srwHeat d j (x + dirVec a) = 0 := by
        intro a
        refine ih ?_
        rw [graphNorm_add_dirVec_zmod]
        intro hcon
        apply h
        push_cast
        rw [← hcon, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      simp [this]

end TongWorld.LatticeWalk

namespace TongWorld.LatticeWalk

open Finset

/-! ### Dimension one: the exact gradient of the truncated Green function -/

/-- In dimension one the kernel satisfies the nearest-neighbour recursion. -/
private theorem srwHeat_one_succ (m : ℕ) (a : ℤ) :
    srwHeat 1 (m + 1) ![a] = (srwHeat 1 m ![a - 1] + srwHeat 1 m ![a + 1]) / 2 := by
  rw [srwHeat_succ_eq_sum_dir]
  have hplus : (![a] : Site 1) + dirVec ((0, true) : Dir 1) = ![a + 1] := by
    funext i
    fin_cases i
    simp [dirVec]
  have hminus : (![a] : Site 1) + dirVec ((0, false) : Dir 1) = ![a - 1] := by
    funext i
    fin_cases i
    simp [dirVec, sub_eq_add_neg]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one, Fintype.sum_bool]
  rw [hplus, hminus, Nat.cast_one, mul_one, add_comm]

/-- `P_0(X_m > y)`, written as a finite sum; the terms beyond the support of
the kernel are zero. -/
noncomputable def srwTail (m : ℕ) (y : ℤ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), srwHeat 1 m ![y + 1 + (k : ℤ)]

/-- Lengthening the horizon does not change the tail sum. -/
private theorem sum_range_srwHeat_eq (m : ℕ) {y : ℤ} (hy : 0 ≤ y) {N : ℕ} (hN : m + 1 ≤ N) :
    ∑ k ∈ Finset.range N, srwHeat 1 m ![y + 1 + (k : ℤ)] = srwTail m y := by
  rw [srwTail, ← Finset.sum_range_add_sum_Ico _ hN]
  have : ∀ k ∈ Finset.Ico (m + 1) N, srwHeat 1 m ![y + 1 + (k : ℤ)] = 0 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine srwHeat_eq_zero_of_lt ?_
    have hk' : (m : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hk.1
    have hval : (0 : ℤ) ≤ y + 1 + (k : ℤ) := by omega
    have : graphNorm (![y + 1 + (k : ℤ)] : Site 1) = (y + 1 + (k : ℤ)).natAbs := by
      simp [graphNorm]
    rw [this]
    omega
  rw [Finset.sum_eq_zero this, add_zero]

/-- The kernel vanishes past the horizon in dimension one. -/
private theorem srwHeat_one_eq_zero_of_gt {m : ℕ} {a : ℤ} (ha : (m : ℤ) < a) :
    srwHeat 1 m ![a] = 0 := by
  refine srwHeat_eq_zero_of_lt ?_
  have : graphNorm (![a] : Site 1) = a.natAbs := by simp [graphNorm]
  rw [this]
  omega

/-- **The exact gradient of the truncated Green function in dimension one.**
For `y ≥ 0`, `g_m(y) - g_m(y+1) = 2 P_0(X_m > y)`. -/
private theorem srwGreen_one_sub (m : ℕ) {y : ℤ} (hy : 0 ≤ y) :
    srwGreen 1 m ![y] - srwGreen 1 m ![y + 1] = 2 * srwTail m y := by
  induction m with
  | zero =>
      simp [srwTail, srwHeat_zero, show y + 1 ≠ 0 by omega]
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx
      have hx0 : x = 0 := Finset.mem_singleton.mp hx
      subst x
      simp
      omega
  | succ m ih =>
      rw [srwGreen_succ, srwGreen_succ]
      have hstep : srwTail (m + 1) y - srwTail m y =
          (srwHeat 1 m ![y] - srwHeat 1 m ![y + 1]) / 2 := by
        set g : ℕ → ℝ := fun k => srwHeat 1 m ![y + (k : ℤ)] with hg
        have hA : srwTail (m + 1) y
            = ∑ k ∈ Finset.range (m + 3), srwHeat 1 (m + 1) ![y + 1 + (k : ℤ)] :=
          (sum_range_srwHeat_eq (m + 1) hy (by omega)).symm
        have hB : srwTail m y
            = ∑ k ∈ Finset.range (m + 3), srwHeat 1 m ![y + 1 + (k : ℤ)] :=
          (sum_range_srwHeat_eq m hy (by omega)).symm
        rw [hA, hB, ← Finset.sum_sub_distrib]
        have hterm : ∀ k ∈ Finset.range (m + 3),
            srwHeat 1 (m + 1) ![y + 1 + (k : ℤ)] - srwHeat 1 m ![y + 1 + (k : ℤ)]
              = ((g k - g (k + 1)) + (g (k + 2) - g (k + 1))) / 2 := by
          intro k _
          rw [show (y + 1 + (k : ℤ)) = (y + 1 + (k : ℤ)) from rfl]
          have h1 := srwHeat_one_succ m (y + 1 + (k : ℤ))
          rw [h1]
          have e1 : y + 1 + (k : ℤ) - 1 = y + (k : ℤ) := by ring
          have e2 : y + 1 + (k : ℤ) + 1 = y + ((k : ℤ) + 2) := by ring
          have e3 : y + 1 + (k : ℤ) = y + ((k : ℤ) + 1) := by ring
          rw [e1, e2, e3]
          simp only [hg]
          push_cast
          ring
        rw [Finset.sum_congr rfl hterm]
        rw [← Finset.sum_div]
        rw [Finset.sum_add_distrib]
        have hs1 : ∑ k ∈ Finset.range (m + 3), (g k - g (k + 1)) = g 0 - g (m + 3) :=
          Finset.sum_range_sub' g (m + 3)
        have hs2 : ∑ k ∈ Finset.range (m + 3), (g (k + 2) - g (k + 1))
            = g (m + 3 + 1) - g 1 := by
          have := Finset.sum_range_sub (fun k => g (k + 1)) (m + 3)
          simpa using this
        rw [hs1, hs2]
        have hz1 : g (m + 3) = 0 := by
          refine srwHeat_one_eq_zero_of_gt ?_
          push_cast
          omega
        have hz2 : g (m + 3 + 1) = 0 := by
          refine srwHeat_one_eq_zero_of_gt ?_
          push_cast
          omega
        rw [hz1, hz2]
        simp only [hg]
        push_cast
        ring_nf
      have : srwTail (m + 1) y = srwTail m y + (srwHeat 1 m ![y] - srwHeat 1 m ![y + 1]) / 2 := by
        linarith [hstep]
      rw [this]
      linarith [ih]

end TongWorld.LatticeWalk

/- Original module: LatticeProb/Walk/SimpleRandomWalkKernels/Lazy.lean -/
/-
The lazy random walk on `ℤ^d`, and its Green function truncated at `R` steps.

This file supplies the objects that Section 8 of Bou-Rabee--Peres,
*Once-reinforced random walk on `ℤ^d` has range exponent at least `d/(d+1)`*,
states its estimates about.  `orrw.tex`, whose display carries the
label `eq:gR`:

  "Let `P` be the transition operator of simple random walk on `ℤ^d`, let
   `Q := ½(I + P)` be its lazy version, and for an integer `R ≥ 1` put
     `g_R := ∑_{r=0}^{R-1} Q^r(0,·)`,
     `osc(g_R) := max g_R - min g_R`."

Nothing here is frozen and nothing here is probabilistic in Mathlib's sense: the
lazy walk enters the paper only through the three deterministic bounds of
`lem:green` (`orrw.tex`), so it is built as a linear operator on
functions and not as a measure on paths.  `osc` is not defined here; the frozen statement
`ORRW/Frozen/Occupation/LazyGreen.lean` of the ORRW formalization
(`nitromannitol/ORRW-Lower-Bound`) states the oscillation bound pairwise instead, which needs no attainment of `max` or `min`.

Modelling decisions.  The labels `W-001` to `W-003` are the entries of the
correspondence table of the ORRW formalization, where these conventions were fixed.

* Convention W-001 (`Q` is an operator, not a matrix).  The paper writes `Q^r(0,x)`
  for the `r`-step transition kernel of the lazy walk.  A kernel on the infinite
  lattice would have to be iterated by an infinite sum, so `Q` is instead the
  one-step operator acting on functions, and `Q^[r] delta0` is the paper's
  `Q^r(0, ·)`.  `TongWorld.LatticeWalk.Q_eq_pushforward` justifies the identification: the `2d`
  unit steps are closed under negation, so averaging a function over the
  neighbours of `x` and pushing a measure forward by one step are literally the
  same operator, and `Q^[r] delta0` is therefore the law of the lazy walk at
  time `r` started from the origin.  Every iterate is a finite sum; no
  summability question arises in the definitions.

* Convention W-002 (the laziness is `1/2`).  `Q` holds with probability `1/2` and
  otherwise steps to a uniform neighbour, so each of the `2d` neighbours gets
  `1/(4d)`.  This is the walk whose `r`-step kernel has no parity obstruction,
  which is what makes the sup bound `C R^{-d/2}` of `lem:green` true for every
  `R` rather than for every `R` of the right parity.

* Convention W-003 (`d = 0` is not special-cased).  At `d = 0` the neighbour sum is
  empty and `4 * (d : ℝ) = 0`, so the second term of `Q` is `0 / 0 = 0` and `Q`
  is multiplication by `1/2`.  Nothing below asserts anything false in that
  degenerate case; the statements that need stochasticity carry `0 < d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TongWorld.LatticeWalk

open Finset

variable {d : ℕ}

/-! ### The lazy step operator -/

/-- One step of the lazy simple random walk on `ℤ^d`, as an operator on
functions: it holds with probability `1/2` and otherwise moves to a uniformly
chosen one of the `2d` neighbours, so

  `(Q f)(x) = (1/2) f(x) + (1/(4d)) ∑_{a} f(x + e_a)`.

Convention W-001: this is the paper's `Q` read as an operator. -/
noncomputable def Q (f : Site d → ℝ) : Site d → ℝ :=
  fun x => f x / 2 + (∑ a : Dir d, f (x + dirVec a)) / (4 * (d : ℝ))

/-- The point mass at the origin. -/
noncomputable def delta0 : Site d → ℝ := fun x => if x = 0 then 1 else 0

/-- The Green function of the lazy walk truncated at `R` steps:

  `g_R(x) = ∑_{r < R} Q^r(0, x)`.

Convention W-001 identifies `Q^[r] delta0` with the paper's `Q^r(0, ·)`. -/
noncomputable def gR (R : ℕ) : Site d → ℝ :=
  fun x => ∑ r ∈ range R, Q^[r] (delta0 : Site d → ℝ) x

/-! ### The identification of `Q^[r] delta0` with the law at time `r`

`TongWorld.LatticeWalk.Q_eq_pushforward` is the content of convention W-001. -/

/-- Flipping the sign bit of a direction negates its unit vector. -/
private theorem dirVec_flip (a : Dir d) : dirVec ((a.1, !a.2) : Dir d) = -dirVec a := by
  funext i
  rcases a with ⟨c, b⟩
  simp only [dirVec, Pi.neg_apply]
  cases b <;> split <;> norm_num

/-- The `2d` unit steps are closed under negation, so a sum over the neighbours
`x + e_a` is the same as a sum over the sites `x - e_a` that step to `x`. -/
private theorem sum_dirVec_symm (f : Site d → ℝ) (x : Site d) :
    ∑ a : Dir d, f (x - dirVec a) = ∑ a : Dir d, f (x + dirVec a) := by
  have key : ∀ a : Dir d, f (x - dirVec a) = f (x + dirVec ((a.1, !a.2) : Dir d)) := by
    intro a
    rw [dirVec_flip a, ← sub_eq_add_neg]
  have hinv : Function.Involutive (fun a : Dir d => ((a.1, !a.2) : Dir d)) := by
    intro a
    simp
  rw [Finset.sum_congr rfl fun a _ => key a]
  exact Fintype.sum_bijective (fun a : Dir d => ((a.1, !a.2) : Dir d)) hinv.bijective
    _ _ fun a => rfl

/-- `Q` is at the same time the averaging operator over neighbours and the
one-step pushforward of a measure, because the `2d` unit steps are closed under
negation.  Consequently `Q^[r] delta0` is the law of the lazy walk at time `r`
started from the origin, which is the paper's `Q^r(0, ·)` (convention W-001). -/
private theorem Q_eq_pushforward (f : Site d → ℝ) (x : Site d) :
    Q f x = f x / 2 + (∑ a : Dir d, f (x - dirVec a)) / (4 * (d : ℝ)) := by
  rw [Q, sum_dirVec_symm]

/-! ### Guards

These keep the definitions above from being junk: `Q` is a Markov operator, its
iterates are nonnegative, and `gR` is not identically zero. -/

/-- `Q` preserves nonnegativity. -/
private theorem Q_nonneg {f : Site d → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Site d) : 0 ≤ Q f x := by
  have h1 : 0 ≤ ∑ a : Dir d, f (x + dirVec a) := Finset.sum_nonneg fun a _ => hf _
  have h2 : (0 : ℝ) ≤ 4 * (d : ℝ) := by positivity
  exact add_nonneg (by linarith [hf x]) (div_nonneg h1 h2)

/-- The row sums of the lazy kernel are `1`: `Q` fixes the constant function
`1`, for every `d ≥ 1`.  This is the stochasticity guard. -/
private theorem Q_one (hd : 0 < d) : Q (fun _ : Site d => (1 : ℝ)) = fun _ => 1 := by
  funext x
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [Q]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one]
  field_simp
  ring

/-- Every iterate of `Q` fixes the constant function `1`. -/
private theorem Q_iterate_one (hd : 0 < d) (r : ℕ) :
    Q^[r] (fun _ : Site d => (1 : ℝ)) = fun _ => 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, Q_one hd, ih]

/-- The point mass is nonnegative. -/
private theorem delta0_nonneg (x : Site d) : 0 ≤ (delta0 : Site d → ℝ) x := by
  rw [delta0]; split <;> norm_num

/-- Every `r`-step transition probability is nonnegative. -/
private theorem iterate_delta0_nonneg (r : ℕ) (x : Site d) :
    0 ≤ Q^[r] (delta0 : Site d → ℝ) x := by
  induction r generalizing x with
  | zero => exact delta0_nonneg x
  | succ r ih => rw [Function.iterate_succ_apply']; exact Q_nonneg (fun y => ih y) x

/-- Laziness alone gives `Q^r(0,0) ≥ 2^{-r}`, so the `r`-step kernel at the
origin is never zero. -/
private theorem half_pow_le_iterate_delta0 (r : ℕ) :
    (1 / 2 : ℝ) ^ r ≤ Q^[r] (delta0 : Site d → ℝ) (0 : Site d) := by
  induction r with
  | zero => simp [delta0]
  | succ r ih =>
    rw [Function.iterate_succ_apply', Q]
    have h1 : 0 ≤ ∑ a : Dir d, Q^[r] (delta0 : Site d → ℝ) ((0 : Site d) + dirVec a) :=
      Finset.sum_nonneg fun a _ => iterate_delta0_nonneg r _
    have h2 : (0 : ℝ) ≤ 4 * (d : ℝ) := by positivity
    have h3 := div_nonneg h1 h2
    have h4 : (1 / 2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ r / 2 := by ring
    rw [h4]
    linarith [ih]

/-- `gR` is nonnegative. -/
private theorem gR_nonneg (R : ℕ) (x : Site d) : 0 ≤ gR R x :=
  Finset.sum_nonneg fun r _ => iterate_delta0_nonneg r x

/-- `gR R (0) ≥ 1` for `R ≥ 1`: the truncated Green function is not the zero
function, so the estimates of `lem:green` are not about a degenerate object. -/
private theorem one_le_gR_zero {R : ℕ} (hR : 1 ≤ R) : 1 ≤ gR R (0 : Site d) := by
  have h0 : (0 : ℕ) ∈ range R := Finset.mem_range.mpr hR
  have hterm : ∀ r ∈ range R, 0 ≤ Q^[r] (delta0 : Site d → ℝ) (0 : Site d) :=
    fun r _ => iterate_delta0_nonneg r _
  have := Finset.single_le_sum (f := fun r => Q^[r] (delta0 : Site d → ℝ) (0 : Site d))
    hterm h0
  simpa [gR, delta0] using this

/-! ### Finite support

The truncated Green function is supported in the box of radius `R`, so the sum
of `|∇ gR|` over all edges of `ℤ^d`, which the frozen statement asserts to be
summable, has only finitely many nonzero terms. -/

/-- Each coordinate of a unit step is `-1`, `0` or `1`. -/
private theorem abs_dirVec_le_one (a : Dir d) (i : Fin d) : |dirVec a i| ≤ 1 := by
  rw [dirVec]
  split <;> [split; skip] <;> norm_num

/-- After `r` steps the lazy walk has moved at most `r` in each coordinate. -/
private theorem iterate_delta0_eq_zero {r : ℕ} {x : Site d} {i : Fin d} (h : (r : ℤ) < |x i|) :
    Q^[r] (delta0 : Site d → ℝ) x = 0 := by
  induction r generalizing x with
  | zero =>
    have hx : x ≠ 0 := by
      intro hx0
      rw [hx0] at h
      simp at h
    simp [delta0, hx]
  | succ r ih =>
    have hr : (r : ℤ) < |x i| := by push_cast at h ⊢; omega
    rw [Function.iterate_succ_apply', Q, ih hr]
    have hzero : ∀ a : Dir d, Q^[r] (delta0 : Site d → ℝ) (x + dirVec a) = 0 := by
      intro a
      refine ih ?_
      have hb : |dirVec a i| ≤ 1 := abs_dirVec_le_one a i
      have hcoord : (x + dirVec a) i = x i + dirVec a i := rfl
      have habs : |x i| ≤ |x i + dirVec a i| + |dirVec a i| := by
        simpa using abs_add_le (x i + dirVec a i) (-(dirVec a i))
      rw [hcoord]
      push_cast at h ⊢
      omega
    rw [Finset.sum_congr rfl (fun a _ => hzero a)]
    simp

/-! ### Each undirected edge is named exactly once

The frozen statement `ORRW/Frozen/Occupation/LazyGreen.lean` of the ORRW
formalization sums the increments of
`g_R` over `Site d × Fin d`, reading `(x, i)` as the edge `{x, x + e_i}`.  The
two lemmas here are what makes that a sum over the undirected edges of `ℤ^d`
with no edge counted twice and none omitted; the frozen constant `4 d^{3/2} √R`
would be wrong for a parametrization that double counts. -/

/-- Distinct pairs name distinct edges. -/
private theorem edgeParam_injective :
    Function.Injective fun p : Site d × Fin d => s(p.1, p.1 + dirVec (p.2, true)) := by
  have hval : ∀ c k : Fin d, dirVec ((c, true) : Dir d) k = if k = c then 1 else 0 := by
    intro c k
    simp [dirVec]
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨hxy, hij⟩ | ⟨hxy, hij⟩
  · have hd : dirVec ((i, true) : Dir d) = dirVec ((j, true) : Dir d) := by
      rw [hxy] at hij
      exact add_left_cancel hij
    have hij' : i = j := by
      by_contra hne
      have h1 := congrFun hd i
      rw [hval i i, hval j i, if_pos rfl, if_neg hne] at h1
      norm_num at h1
    simp only [Prod.mk.injEq]
    exact ⟨hxy, hij'⟩
  · exfalso
    have hsum : dirVec ((j, true) : Dir d) + dirVec ((i, true) : Dir d) = 0 := by
      rw [hxy] at hij
      refine add_left_cancel (a := y) ?_
      rw [add_zero, ← add_assoc]
      exact hij
    have h5 := congrFun hsum i
    rw [Pi.add_apply, Pi.zero_apply, hval i i, if_pos rfl] at h5
    have h6 : (0 : ℤ) ≤ dirVec ((j, true) : Dir d) i := by
      rw [hval j i]
      split <;> norm_num
    omega

/-- Every undirected edge of `ℤ^d` is named by some pair. -/
private theorem edgeParam_surjective (x : Site d) (a : Dir d) :
    ∃ p : Site d × Fin d, s(x, x + dirVec a) = s(p.1, p.1 + dirVec (p.2, true)) := by
  rcases a with ⟨c, b⟩
  cases b
  · have hflip : dirVec ((c, false) : Dir d) = -dirVec ((c, true) : Dir d) := by
      have h' : dirVec ((c, true) : Dir d) = -dirVec ((c, false) : Dir d) :=
        dirVec_flip ((c, false) : Dir d)
      rw [h', neg_neg]
    refine ⟨(x + dirVec ((c, false) : Dir d), c), ?_⟩
    rw [hflip, show x + -dirVec ((c, true) : Dir d) + dirVec ((c, true) : Dir d) = x by abel]
    exact Sym2.eq_swap
  · exact ⟨(x, c), rfl⟩

/-- The box of radius `k` in `ℤ^d`, as a `Finset`. -/
noncomputable def originBox (d k : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(k : ℤ)) (k : ℤ)

/-- Provides a witness that the box of radius k around the origin does not exhaust the lattice, so the exit-time and resistance arguments always have a site outside to escape to. -/
private theorem exists_of_notMem_box {k : ℕ} {x : Site d} (hx : x ∉ originBox d k) :
    ∃ i : Fin d, (k : ℤ) < |x i| := by
  by_contra hc
  push_neg at hc
  exact hx (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp (hc i)))

/-- `g_R` vanishes outside the box of radius `R`. -/
private theorem gR_eq_zero_of_lt {R : ℕ} {x : Site d} {i : Fin d} (h : (R : ℤ) < |x i|) :
    gR R x = 0 := by
  simp only [gR]
  refine Finset.sum_eq_zero fun r hr => iterate_delta0_eq_zero (i := i) ?_
  have hrR : r < R := Finset.mem_range.mp hr
  omega

/-- The family whose sum is the total variation of `g_R` over the edges of
`ℤ^d`, in the parametrization of that frozen statement, is summable: it vanishes off the
finite set `originBox d (R+1) ×ˢ univ`.  This is what makes the `Summable` conjunct of
`TongWorld.LatticeWalk.Frozen.lazy_green_bounds` a true assertion rather than a hope. -/
private theorem summable_gR_gradient (R : ℕ) :
    Summable fun p : Site d × Fin d => |gR R (p.1 + dirVec (p.2, true)) - gR R p.1| := by
  refine summable_of_ne_finset_zero
    (s := originBox d (R + 1) ×ˢ (Finset.univ : Finset (Fin d))) ?_
  intro p hp
  have hp1 : p.1 ∉ originBox d (R + 1) := fun h =>
    hp (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
  obtain ⟨j, hj⟩ := exists_of_notMem_box hp1
  have h1 : gR R p.1 = 0 := by
    refine gR_eq_zero_of_lt (i := j) ?_
    push_cast at hj ⊢
    omega
  have h2 : gR R (p.1 + dirVec (p.2, true)) = 0 := by
    refine gR_eq_zero_of_lt (i := j) ?_
    have hb : |dirVec ((p.2, true) : Dir d) j| ≤ 1 := abs_dirVec_le_one _ j
    have hcoord : (p.1 + dirVec ((p.2, true) : Dir d)) j
        = p.1 j + dirVec ((p.2, true) : Dir d) j := rfl
    have habs : |p.1 j| ≤ |p.1 j + dirVec ((p.2, true) : Dir d) j|
        + |dirVec ((p.2, true) : Dir d) j| := by
      simpa using abs_add_le (p.1 j + dirVec ((p.2, true) : Dir d) j)
        (-(dirVec ((p.2, true) : Dir d) j))
    rw [hcoord]
    push_cast at hj ⊢
    omega
  rw [h1, h2]
  norm_num

end TongWorld.LatticeWalk

/- Original module: LatticeProb/Walk/SimpleRandomWalkKernels/OneDim.lean -/
/-
The one-dimensional lazy walk kernel, used by Section 8 of `orrw.tex`.

The proof of `lem:green` (`orrw.tex`) realizes a step of the lazy walk
`Q` on `ℤ^d` by choosing a coordinate uniformly and taking a lazy step in it,
staying with probability `1/2` and moving either way with probability `1/4`.
The `m`-step law of that one-dimensional walk is

  `p_m(k) = 4^{-m} binom(2m, m+k)`,

which is what `TongWorld.LatticeWalk.P1` is.  The paper uses four properties of it: it is a
probability distribution, it is symmetric and unimodal, its maximum
`p_m(0)` is at most `(m+1)^{-1/2}`, and consequently
`∑_k |p_m(k+1) - p_m(k)| = 2 p_m(0)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TongWorld.LatticeWalk

open Finset

/-! ### Binomial coefficients with an integer lower index -/

/-- `binom n j` for an integer `j`, extended by `0` to `j < 0`.  `Nat.choose`
already vanishes for `j > n`. -/
noncomputable def binomZ (n : ℕ) (j : ℤ) : ℝ :=
  if 0 ≤ j then (n.choose j.toNat : ℝ) else 0

/-- The one-dimensional lazy walk's step law assigns nonnegative weight to every site, the basic positivity fact underlying its use as a probability distribution. -/
private lemma binomZ_nonneg (n : ℕ) (j : ℤ) : 0 ≤ binomZ n j := by
  unfold binomZ; split <;> positivity

/-- Provides the vanishing of the one-dimensional lazy walk kernel at negative sites, so the distribution can be summed over all of ℤ without case analysis. -/
private lemma binomZ_of_neg {n : ℕ} {j : ℤ} (h : j < 0) : binomZ n j = 0 := by
  unfold binomZ; rw [if_neg (by omega)]

/-- Bridges the integer-valued binomial coefficient to its natural-number counterpart so the one-dimensional walk probabilities can be handled with standard binomial estimates. -/
private lemma binomZ_natCast (n j : ℕ) : binomZ n (j : ℤ) = (n.choose j : ℝ) := by
  unfold binomZ; rw [if_pos (by positivity)]; simp

/-- The one-dimensional lazy walk's step law vanishes outside its range, since the generalized binomial coefficient is zero when the offset exceeds the number of steps. -/
private lemma binomZ_of_lt {n : ℕ} {j : ℤ} (h : (n : ℤ) < j) : binomZ n j = 0 := by
  have hj : 0 ≤ j := by omega
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = (t : ℤ) := ⟨j.toNat, by omega⟩
  rw [binomZ_natCast]
  have : n < t := by exact_mod_cast h
  simp [Nat.choose_eq_zero_of_lt this]

/-- Records the Pascal-style recurrence for the one-dimensional lazy walk kernel, letting the m-step law be built up inductively for the Section 8 estimates. -/
private lemma binomZ_succ (n : ℕ) (j : ℤ) : binomZ (n + 1) j = binomZ n (j - 1) + binomZ n j := by
  rcases lt_trichotomy j 0 with h | h | h
  · rw [binomZ_of_neg h, binomZ_of_neg (by omega), binomZ_of_neg h]; ring
  · subst h
    rw [binomZ_of_neg (by norm_num : (0 : ℤ) - 1 < 0),
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from by norm_num, binomZ_natCast, binomZ_natCast]
    simp
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = (t : ℕ) + 1 := ⟨(j - 1).toNat, by omega⟩
    have h1 : ((t : ℤ) + 1) - 1 = (t : ℤ) := by ring
    have h2 : ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2, binomZ_natCast, binomZ_natCast, binomZ_natCast]
    rw [Nat.choose_succ_succ]
    push_cast; ring

/-- Symmetry of the one-dimensional lazy walk kernel, reflecting the index about the midpoint of its range. -/
private lemma binomZ_symm (n : ℕ) (j : ℤ) : binomZ n ((n : ℤ) - j) = binomZ n j := by
  rcases lt_trichotomy j 0 with h | h | h
  · rw [binomZ_of_neg h, binomZ_of_lt (by omega)]
  · subst h
    rw [show (n : ℤ) - 0 = ((n : ℕ) : ℤ) from by ring, binomZ_natCast,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from by norm_num, binomZ_natCast]
    simp
  · by_cases hjn : (n : ℤ) < j
    · rw [binomZ_of_lt hjn, binomZ_of_neg (by omega)]
    · push_neg at hjn
      obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = (t : ℤ) := ⟨j.toNat, by omega⟩
      have htn : t ≤ n := by exact_mod_cast hjn
      have : (n : ℤ) - (t : ℤ) = ((n - t : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub htn]; ring
      rw [this, binomZ_natCast, binomZ_natCast, Nat.choose_symm htn]

/-- The middle binomial coefficient is the largest. -/
private lemma binomZ_le_middle (m : ℕ) (j : ℤ) : binomZ (2 * m) j ≤ binomZ (2 * m) (m : ℤ) := by
  have hmid : binomZ (2 * m) (m : ℤ) = ((2 * m).choose m : ℝ) := binomZ_natCast _ _
  rcases lt_or_ge j 0 with h | h
  · rw [binomZ_of_neg h, hmid]; positivity
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = (t : ℤ) := ⟨j.toNat, by omega⟩
    rw [binomZ_natCast, hmid]
    have := Nat.choose_le_middle t (2 * m)
    have h2 : 2 * m / 2 = m := by omega
    rw [h2] at this
    exact_mod_cast this

/-- On the right half the binomial coefficients decrease. -/
private lemma binomZ_antitone (m : ℕ) {j : ℤ} (h : (m : ℤ) ≤ j) :
    binomZ (2 * m) (j + 1) ≤ binomZ (2 * m) j := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = (t : ℤ) := ⟨j.toNat, by omega⟩
  have hmt : m ≤ t := by exact_mod_cast h
  by_cases hle : t + 1 ≤ 2 * m
  · have e1 : ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, binomZ_natCast, binomZ_natCast]
    have hr : 2 * m - (t + 1) < 2 * m / 2 := by omega
    have key := Nat.choose_le_succ_of_lt_half_left (n := 2 * m) (r := 2 * m - (t + 1)) hr
    have e2 : 2 * m - (t + 1) + 1 = 2 * m - t := by omega
    rw [e2] at key
    rw [Nat.choose_symm hle, Nat.choose_symm (by omega : t ≤ 2 * m)] at key
    exact_mod_cast key
  · have : ((2 * m : ℕ) : ℤ) < (t : ℤ) + 1 := by push_cast; omega
    rw [binomZ_of_lt this]
    exact binomZ_nonneg _ _

/-! ### The one-dimensional lazy kernel -/

/-- `P1 m k = 4^{-m} binom(2m, m+k)` is the `m`-step law of the lazy walk on
`ℤ` that stays with probability `1/2` and moves either way with probability
`1/4`. -/
noncomputable def P1 (m : ℕ) (k : ℤ) : ℝ := binomZ (2 * m) ((m : ℤ) + k) / 4 ^ m

/-- The one-dimensional lazy walk kernel is a probability weight, being nonnegative at every site. -/
private lemma P1_nonneg (m : ℕ) (k : ℤ) : 0 ≤ P1 m k :=
  div_nonneg (binomZ_nonneg _ _) (by positivity)

/-- The zero-step law of the one-dimensional lazy walk is a point mass at the origin, anchoring the inductive description of the kernel. -/
private lemma P1_zero_step (k : ℤ) : P1 0 k = if k = 0 then 1 else 0 := by
  have h : P1 0 k = binomZ 0 k := by
    unfold P1; norm_num
  rw [h]
  unfold binomZ
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [if_neg (by omega), if_neg (by omega)]
  · subst hk; norm_num
  · rw [if_pos (by omega), if_neg (by omega),
      Nat.choose_eq_zero_of_lt (by omega : 0 < k.toNat)]
    norm_num

/-- The lazy one-step recursion, which is what makes `P1` the law of the lazy
walk: `p_{m+1}(k) = p_m(k)/2 + p_m(k-1)/4 + p_m(k+1)/4`. -/
private lemma P1_succ (m : ℕ) (k : ℤ) :
    P1 (m + 1) k = P1 m k / 2 + P1 m (k - 1) / 4 + P1 m (k + 1) / 4 := by
  have hpow : (4 : ℝ) ^ (m + 1) = 4 ^ m * 4 := by ring
  have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
  have key : binomZ (2 * (m + 1)) (((m : ℤ) + 1) + k)
      = 2 * binomZ (2 * m) ((m : ℤ) + k) + binomZ (2 * m) ((m : ℤ) + (k - 1))
        + binomZ (2 * m) ((m : ℤ) + (k + 1)) := by
    rw [e, binomZ_succ, binomZ_succ, binomZ_succ]
    have a1 : ((m : ℤ) + 1 + k) - 1 - 1 = (m : ℤ) + (k - 1) := by ring
    have a2 : ((m : ℤ) + 1 + k) - 1 = (m : ℤ) + k := by ring
    have a3 : ((m : ℤ) + 1 + k) = (m : ℤ) + (k + 1) := by ring
    rw [a1, a2, a3]; ring
  unfold P1
  push_cast
  rw [hpow, key]
  field_simp
  ring

/-- Records the symmetry of the one-dimensional lazy walk's step law, so the kernel's mass at −k matches its mass at k. -/
private lemma P1_symm (m : ℕ) (k : ℤ) : P1 m (-k) = P1 m k := by
  unfold P1
  congr 1
  have : ((2 * m : ℕ) : ℤ) - ((m : ℤ) + k) = (m : ℤ) + (-k) := by push_cast; ring
  rw [← this, binomZ_symm]

/-- The one-dimensional lazy walk kernel vanishes outside the range where the displacement cannot exceed the number of steps, so the mass is supported on sites within distance m of the origin. -/
private lemma P1_eq_zero {m : ℕ} {k : ℤ} (h : (m : ℤ) < |k|) : P1 m k = 0 := by
  unfold P1
  rcases abs_cases k with ⟨hk, _⟩ | ⟨hk, _⟩
  · rw [binomZ_of_lt (by push_cast; omega), zero_div]
  · rw [binomZ_of_neg (by omega), zero_div]

/-- The one-dimensional lazy walk kernel is maximized at the origin, the unimodality used to bound the potential in the green kernel estimate. -/
private lemma P1_le_max (m : ℕ) (k : ℤ) : P1 m k ≤ P1 m 0 := by
  unfold P1
  have h0 : (m : ℤ) + 0 = (m : ℤ) := by ring
  have h4 : (0 : ℝ) ≤ ((4 : ℝ) ^ m)⁻¹ := by positivity
  rw [h0]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (binomZ_le_middle m ((m : ℤ) + k)) h4

/-- `P1 m` is nonincreasing to the right of the origin. -/
private lemma P1_antitone (m : ℕ) {k : ℤ} (h : 0 ≤ k) : P1 m (k + 1) ≤ P1 m k := by
  unfold P1
  have e : (m : ℤ) + (k + 1) = ((m : ℤ) + k) + 1 := by ring
  have h4 : (0 : ℝ) ≤ ((4 : ℝ) ^ m)⁻¹ := by positivity
  rw [e]
  simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right (binomZ_antitone m (by omega : (m : ℤ) ≤ (m : ℤ) + k)) h4

/-- `P1 m` is nondecreasing to the left of the origin. -/
private lemma P1_monotone_left (m : ℕ) {k : ℤ} (h : k + 1 ≤ 0) : P1 m k ≤ P1 m (k + 1) := by
  have h1 : P1 m k = P1 m (-k) := (P1_symm m k).symm
  have h2 : P1 m (k + 1) = P1 m (-(k + 1)) := (P1_symm m (k + 1)).symm
  rw [h1, h2]
  have e : -k = -(k + 1) + 1 := by ring
  rw [e]
  exact P1_antitone m (by omega)



/-! ### Total mass -/

/-- The one-dimensional lazy walk mass p_m(k) vanishes off the range of sites reachable in m steps. -/
private lemma P1_eq_zero_of_notMem {m : ℕ} {k : ℤ} (h : k ∉ Finset.Icc (-(m : ℤ)) (m : ℤ)) :
    P1 m k = 0 := by
  refine P1_eq_zero ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-- The one-dimensional lazy walk law is summable, so its total mass and range sums can be handled by infinite-sum machinery. -/
private lemma P1_summable (m : ℕ) : Summable (P1 m) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(m : ℤ)) (m : ℤ))
    fun _ hk => P1_eq_zero_of_notMem hk

/-- Summing the one-dimensional lazy walk weights over the whole range gives the total probability mass, so the distribution property of `p_m` can be used with finite sums. -/
private lemma tsum_P1_eq_sum (m : ℕ) :
    ∑' k : ℤ, P1 m k = ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), P1 m k :=
  tsum_eq_sum fun _ hk => P1_eq_zero_of_notMem hk

/-- Shifting the site by a constant leaves the total weight of the one-dimensional lazy walk kernel unchanged, so the kernel sums to one over the whole range. -/
private lemma tsum_P1_shift (m : ℕ) (c : ℤ) : ∑' k : ℤ, P1 m (k + c) = ∑' k : ℤ, P1 m k :=
  Equiv.tsum_eq (Equiv.addRight c) (P1 m)

/-- The one-dimensional lazy walk kernel is a probability distribution over its range, the first of the four properties used in the Green function estimate. -/
private lemma tsum_P1 (m : ℕ) : ∑' k : ℤ, P1 m k = 1 := by
  induction m with
  | zero =>
    have : ∀ k : ℤ, P1 0 k = if k = 0 then (1 : ℝ) else 0 := P1_zero_step
    simp [this]
  | succ m ih =>
    have hsplit : ∀ k : ℤ,
        P1 (m + 1) k = P1 m (k + 0) / 2 + P1 m (k + (-1)) / 4 + P1 m (k + 1) / 4 := by
      intro k
      have := P1_succ m k
      simp only [add_zero]
      rw [this]
      ring_nf
    have hs0 : Summable (fun k : ℤ => P1 m (k + 0)) :=
      (P1_summable m).comp_injective (add_left_injective (0 : ℤ))
    have hs1 : Summable (fun k : ℤ => P1 m (k + (-1))) :=
      (P1_summable m).comp_injective (add_left_injective (-1 : ℤ))
    have hs2 : Summable (fun k : ℤ => P1 m (k + 1)) :=
      (P1_summable m).comp_injective (add_left_injective (1 : ℤ))
    calc ∑' k : ℤ, P1 (m + 1) k
        = ∑' k : ℤ, (P1 m (k + 0) / 2 + P1 m (k + (-1)) / 4 + P1 m (k + 1) / 4) := by
          exact tsum_congr hsplit
      _ = (∑' k : ℤ, P1 m (k + 0)) / 2 + (∑' k : ℤ, P1 m (k + (-1))) / 4
            + (∑' k : ℤ, P1 m (k + 1)) / 4 := by
          rw [Summable.tsum_add ((hs0.div_const 2).add (hs1.div_const 4)) (hs2.div_const 4),
            Summable.tsum_add (hs0.div_const 2) (hs1.div_const 4), tsum_div_const,
            tsum_div_const, tsum_div_const]
      _ = 1 := by
          rw [tsum_P1_shift, tsum_P1_shift, tsum_P1_shift, ih]; norm_num

/-! ### The maximum -/

/-- Records the value of the one-dimensional lazy walk kernel at the origin, the maximum used to bound the potential in the proof of the Green function estimate. -/
private lemma P1_zero_eq (m : ℕ) : P1 m 0 = (Nat.centralBinom m : ℝ) / 4 ^ m := by
  unfold P1 Nat.centralBinom
  rw [show (m : ℤ) + 0 = ((m : ℕ) : ℤ) from by ring, binomZ_natCast]

/-- The central weight of the one-dimensional lazy walk kernel is strictly positive, so it can serve as a probability mass at the origin. -/
private lemma P1_zero_pos (m : ℕ) : 0 < P1 m 0 := by
  rw [P1_zero_eq]
  have := Nat.centralBinom_pos m
  positivity

/-- Relates the peak weight of the one-dimensional lazy walk at consecutive times, giving the recurrence needed to bound the maximum by the inverse square root of the time. -/
private lemma P1_zero_succ (m : ℕ) : P1 (m + 1) 0 = (2 * m + 1) / (2 * m + 2) * P1 m 0 := by
  have key : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ)
      = 2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
    have := Nat.succ_mul_centralBinom_succ m
    have h2 : (((m + 1) * Nat.centralBinom (m + 1) : ℕ) : ℝ)
        = ((2 * (2 * m + 1) * Nat.centralBinom m : ℕ) : ℝ) := by rw [this]
    push_cast at h2
    linarith
  rw [P1_zero_eq, P1_zero_eq]
  have h4 : (0 : ℝ) < 4 ^ m := by positivity
  have hm : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have hp : (4 : ℝ) ^ (m + 1) = 4 * 4 ^ m := by ring
  have hR : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * ((Nat.centralBinom m : ℝ) / 4 ^ m)
      = ((2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ)) / ((2 * (m : ℝ) + 2) * 4 ^ m) :=
    div_mul_div_comm _ _ _ _
  rw [hp, hR, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 * (4 : ℝ) ^ m) * key

/-- `p_m(0) ≤ (m+1)^{-1/2}`: the paper's induction from
`p_{m+1}(0)/p_m(0) = (2m+1)/(2m+2)` (`orrw.tex`). -/
private lemma P1_zero_le_inv_sqrt (m : ℕ) : P1 m 0 ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
  induction m with
  | zero =>
    have h0 : P1 0 0 = 1 := by rw [P1_zero_eq]; norm_num [Nat.centralBinom]
    rw [h0]
    norm_num
  | succ m ih =>
    have hs1 : Real.sqrt ((m : ℝ) + 1) > 0 := Real.sqrt_pos.mpr (by positivity)
    have hs2 : Real.sqrt (((m : ℝ) + 1) + 1) > 0 := Real.sqrt_pos.mpr (by positivity)
    have e1 : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    have e2 : Real.sqrt (((m : ℝ) + 1) + 1) ^ 2 = ((m : ℝ) + 1) + 1 :=
      Real.sq_sqrt (by positivity)
    have hratio : (0 : ℝ) ≤ (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) := by positivity
    have hstep : P1 (m + 1) 0 ≤ (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * (1 / Real.sqrt ((m : ℝ) + 1)) := by
      rw [P1_zero_succ]
      exact mul_le_mul_of_nonneg_left ih hratio
    have hfin : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * (1 / Real.sqrt ((m : ℝ) + 1))
        ≤ 1 / Real.sqrt (((m : ℝ) + 1) + 1) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hs1, hs2, e1, e2, sq_nonneg (Real.sqrt ((m:ℝ)+1) - Real.sqrt (((m:ℝ)+1)+1)),
        mul_pos hs1 hs2]
    calc P1 (m + 1) 0 ≤ _ := hstep
      _ ≤ 1 / Real.sqrt (((m : ℝ) + 1) + 1) := hfin
      _ = 1 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by push_cast; ring_nf

/-! ### Total variation of the discrete gradient

`∑_k |p_m(k+1) - p_m(k)| = 2 p_m(0)` (`orrw.tex`), which holds because
`p_m` is symmetric and unimodal, so the sum telescopes on each side of the
origin. -/

private lemma sum_Icc_tele (g : ℤ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), (g k - g (k + 1)) = g 0 - g ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hset : Finset.Icc (0 : ℤ) ((n : ℤ) + 1)
          = insert ((n : ℤ) + 1) (Finset.Icc (0 : ℤ) (n : ℤ)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : ((n : ℤ) + 1) ∉ Finset.Icc (0 : ℤ) (n : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have hc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [hc, hset, Finset.sum_insert hnot, ih]
      ring

/-- The total variation of the one-dimensional lazy walk kernel across its range is exactly twice its peak weight at the origin. -/
private lemma sum_abs_diff_P1_right (m : ℕ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), |P1 m (k + 1) - P1 m k| = P1 m 0 := by
  have h1 : ∀ k ∈ Finset.Icc (0 : ℤ) (m : ℤ),
      |P1 m (k + 1) - P1 m k| = P1 m k - P1 m (k + 1) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have := P1_antitone m hk.1
    rw [abs_of_nonpos (by linarith)]
    ring
  have hz : P1 m ((m : ℤ) + 1) = 0 := by
    refine P1_eq_zero ?_
    rw [abs_of_nonneg (by positivity)]
    omega
  rw [Finset.sum_congr rfl h1, sum_Icc_tele, hz]
  ring

/-- The total variation of the one-dimensional lazy walk kernel over its range equals twice its peak weight at the origin. -/
private lemma sum_abs_diff_P1_left (m : ℕ) :
    ∑ k ∈ Finset.Icc (-(m : ℤ) - 1) (-1), |P1 m (k + 1) - P1 m k| = P1 m 0 := by
  rw [← sum_abs_diff_P1_right m]
  refine Finset.sum_nbij' (fun k => -k - 1) (fun l => -l - 1) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
  · intro a _; ring
  · intro a _; ring
  · intro a _
    have e1 : P1 m ((-a - 1) + 1) = P1 m a := by
      have : (-a - 1) + 1 = -a := by ring
      rw [this, P1_symm]
    have e2 : P1 m (-a - 1) = P1 m (a + 1) := by
      have : -a - 1 = -(a + 1) := by ring
      rw [this, P1_symm]
    rw [e1, e2, abs_sub_comm]

/-- The one-dimensional lazy walk kernel vanishes outside its range, so the total variation sum over adjacent differences only involves sites within the walk's reach. -/
private lemma abs_diff_P1_eq_zero_of_notMem {m : ℕ} {k : ℤ}
    (h : k ∉ Finset.Icc (-(m : ℤ) - 1) (m : ℤ)) : |P1 m (k + 1) - P1 m k| = 0 := by
  simp only [Finset.mem_Icc, not_and_or, not_le] at h
  have h1 : P1 m k = 0 := by
    refine P1_eq_zero ?_
    rcases h with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have h2 : P1 m (k + 1) = 0 := by
    refine P1_eq_zero ?_
    rcases h with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  rw [h1, h2]; simp

/-- `∑_k |p_m(k+1) - p_m(k)| = 2 p_m(0)`. -/
private lemma tsum_abs_diff_P1 (m : ℕ) : ∑' k : ℤ, |P1 m (k + 1) - P1 m k| = 2 * P1 m 0 := by
  have hsum : ∑' k : ℤ, |P1 m (k + 1) - P1 m k|
      = ∑ k ∈ Finset.Icc (-(m : ℤ) - 1) (m : ℤ), |P1 m (k + 1) - P1 m k| :=
    tsum_eq_sum fun _ hk => abs_diff_P1_eq_zero_of_notMem hk
  have hset : Finset.Icc (-(m : ℤ) - 1) (m : ℤ)
      = Finset.Icc (-(m : ℤ) - 1) (-1) ∪ Finset.Icc (0 : ℤ) (m : ℤ) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-(m : ℤ) - 1) (-1)) (Finset.Icc (0 : ℤ) (m : ℤ)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_Icc] at ha hb
    omega
  rw [hsum, hset, Finset.sum_union hdisj, sum_abs_diff_P1_left, sum_abs_diff_P1_right]
  ring

/-- The total variation sum of the one-dimensional lazy walk kernel's successive differences converges, as needed for the variation bound used in the Green function estimate. -/
private lemma summable_abs_diff_P1 (m : ℕ) : Summable (fun k : ℤ => |P1 m (k + 1) - P1 m k|) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(m : ℤ) - 1) (m : ℤ))
    fun _ hk => abs_diff_P1_eq_zero_of_notMem hk

/-! ### Sums over a box large enough to contain the support -/

/-- Supplies the vanishing case of the one-dimensional lazy walk kernel, showing the step mass p_m(k) is zero once the displacement k leaves the reachable range, so sums over a window can be truncated at the exit sites. -/
private lemma P1_eq_zero_of_notMem_Icc {m L : ℕ} (hmL : m ≤ L) {k : ℤ}
    (h : k ∉ Finset.Icc (-(L : ℤ)) (L : ℤ)) : P1 m k = 0 := by
  refine P1_eq_zero ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at h
  have hL : (m : ℤ) ≤ (L : ℤ) := by exact_mod_cast hmL
  rcases h with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-- Bounds the total one-dimensional walk weight over a finite interval of sites, providing the truncated range estimate needed when the exit-time analysis restricts the kernel to sites within distance L. -/
private lemma sum_P1_Icc {m L : ℕ} (hmL : m ≤ L) :
    ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), P1 m k = 1 := by
  rw [← tsum_P1 m, tsum_eq_sum (s := Finset.Icc (-(L : ℤ)) (L : ℤ))
    fun _ hk => P1_eq_zero_of_notMem_Icc hmL hk]

/-- The one-dimensional lazy walk kernel vanishes outside the range where its binomial formula applies, so the mass beyond the window of width L contributes nothing once m + 1 ≤ L. -/
private lemma abs_diff_P1_eq_zero_of_notMem_Icc {m L : ℕ} (hmL : m + 1 ≤ L) {k : ℤ}
    (h : k ∉ Finset.Icc (-(L : ℤ)) (L : ℤ)) : |P1 m (k + 1) - P1 m k| = 0 := by
  refine abs_diff_P1_eq_zero_of_notMem (m := m) (k := k) ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at h ⊢
  have hL : (m : ℤ) + 1 ≤ (L : ℤ) := by exact_mod_cast hmL
  omega

/-- Bounds the total variation of the one-dimensional lazy walk kernel over an interval by twice its peak, the estimate needed for the charge comparison at the exit site. -/
private lemma sum_abs_diff_P1_Icc {m L : ℕ} (hmL : m + 1 ≤ L) :
    ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), |P1 m (k + 1) - P1 m k| = 2 * P1 m 0 := by
  rw [← tsum_abs_diff_P1 m, tsum_eq_sum (s := Finset.Icc (-(L : ℤ)) (L : ℤ))
    fun _ hk => abs_diff_P1_eq_zero_of_notMem_Icc hmL hk]

/-- The maximum of the `m`-step law, in the form used by `lem:green`. -/
private lemma two_mul_P1_zero_le (m : ℕ) : 2 * P1 m 0 ≤ 2 / Real.sqrt ((m : ℝ) + 1) := by
  have h := P1_zero_le_inv_sqrt m
  rw [div_eq_mul_inv]
  rw [one_div] at h
  linarith

end TongWorld.LatticeWalk

/- Original module: LatticeProb/Walk/SimpleRandomWalkKernels/Decomp.lean -/
/-
The coordinate decomposition of the lazy walk on `ℤ^d`.

`orrw.tex` realizes one step of `Q` by choosing a coordinate
uniformly and taking a lazy step in it.  Iterating, the `r`-step kernel is the
average over all `d^r` coordinate schedules `c : Fin r → Fin d` of the product
kernel `∏_i p_{N_i(c)}(x_i)`, where `N_i(c)` counts the steps at which `c`
selects coordinate `i`.  That is `TongWorld.LatticeWalk.iterate_delta0_eq` below, and every
estimate of `lem:green` is read off from it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TongWorld.LatticeWalk

open Finset

variable {d : ℕ}

/-! ### The product kernel -/

/-- The product of one-dimensional lazy kernels, coordinate `i` run for `n i`
steps. -/
noncomputable def K (n : Fin d → ℕ) (x : Site d) : ℝ := ∏ i, P1 (n i) (x i)

/-- The averaged product kernel for the coordinate decomposition assigns nonnegative weight to every site, the positivity fact needed when reading estimates off the iterate formula. -/
private lemma K_nonneg (n : Fin d → ℕ) (x : Site d) : 0 ≤ K n x :=
  Finset.prod_nonneg fun _ _ => P1_nonneg _ _

/-- Adding a unit step along coordinate j to a site x leaves the site unchanged when the direction is trivial, providing the basic site-update fact used to decompose walk steps coordinatewise. -/
private lemma add_dirVec_true_apply (x : Site d) (i j : Fin d) :
    (x + dirVec ((i, true) : Dir d)) j = if j = i then x j + 1 else x j := by
  have h : dirVec ((i, true) : Dir d) j = if j = i then 1 else 0 := by unfold dirVec; simp
  show x j + dirVec ((i, true) : Dir d) j = _
  rw [h]
  split <;> ring

/-- A site never equals the sum of a coordinate direction applied to itself, ruling out degenerate displacement when comparing coordinate increments. -/
private lemma add_dirVec_false_apply (x : Site d) (i j : Fin d) :
    (x + dirVec ((i, false) : Dir d)) j = if j = i then x j - 1 else x j := by
  have h : dirVec ((i, false) : Dir d) j = if j = i then -1 else 0 := by unfold dirVec; simp
  show x j + dirVec ((i, false) : Dir d) j = _
  rw [h]
  split <;> ring

/-- Expresses the r-step kernel of the lazy walk as the one-coordinate marginal, factoring out the coordinate i being erased. -/
private lemma K_eq_mul_erase (n : Fin d → ℕ) (x : Site d) (i : Fin d) :
    K n x = P1 (n i) (x i) * ∏ j ∈ Finset.univ.erase i, P1 (n j) (x j) :=
  (Finset.mul_prod_erase Finset.univ (fun j => P1 (n j) (x j)) (Finset.mem_univ i)).symm

/-- Shifting a site by one unit along a coordinate increases the walk's potential there, the monotonicity underlying the charge estimates. -/
private lemma K_shift_pos (n : Fin d → ℕ) (x : Site d) (i : Fin d) :
    K n (x + dirVec ((i, true) : Dir d))
      = P1 (n i) (x i + 1) * ∏ j ∈ Finset.univ.erase i, P1 (n j) (x j) := by
  rw [K_eq_mul_erase n (x + dirVec ((i, true) : Dir d)) i, add_dirVec_true_apply, if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [add_dirVec_true_apply, if_neg (Finset.ne_of_mem_erase hj)]

/-- Expresses translation invariance of the walk's kernel under shifting the site by a negative unit step along coordinate i, the basic symmetry used when comparing weights at neighboring sites. -/
private lemma K_shift_neg (n : Fin d → ℕ) (x : Site d) (i : Fin d) :
    K n (x + dirVec ((i, false) : Dir d))
      = P1 (n i) (x i - 1) * ∏ j ∈ Finset.univ.erase i, P1 (n j) (x j) := by
  rw [K_eq_mul_erase n (x + dirVec ((i, false) : Dir d)) i, add_dirVec_false_apply, if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [add_dirVec_false_apply, if_neg (Finset.ne_of_mem_erase hj)]

/-- One lazy step in coordinate `i` advances the `i`-th factor of the product
kernel by one, which is the operator identity behind `TongWorld.LatticeWalk.iterate_delta0_eq`. -/
private lemma K_bump (n : Fin d → ℕ) (x : Site d) (i : Fin d) :
    K (Function.update n i (n i + 1)) x
      = K n x / 2 + K n (x + dirVec (i, true)) / 4 + K n (x + dirVec (i, false)) / 4 := by
  rw [K_eq_mul_erase _ x i, K_eq_mul_erase n x i, K_shift_pos, K_shift_neg]
  simp only [Function.update_self]
  have herase : ∀ j ∈ Finset.univ.erase i,
      P1 (Function.update n i (n i + 1) j) (x j) = P1 (n j) (x j) := by
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.prod_congr rfl herase, P1_succ]
  ring

/-! ### Coordinate schedules -/

/-- How often the schedule `c` selects coordinate `i`. -/
def cnt {r : ℕ} (c : Fin r → Fin d) (i : Fin d) : ℕ := ∑ t : Fin r, if c t = i then 1 else 0

/-- The empty coordinate schedule assigns zero steps to every coordinate, anchoring the recursion by which step counts are built up along longer schedules. -/
private lemma cnt_zero (c : Fin 0 → Fin d) : cnt c = fun _ => 0 := by
  funext i; simp [cnt]

/-- Extends a coordinate schedule of length r by appending a final coordinate choice, providing the inductive step for iterating the one-step decomposition of the lazy walk's kernel. -/
private lemma cnt_snoc {r : ℕ} (c : Fin r → Fin d) (i : Fin d) :
    cnt (Fin.snoc c i : Fin (r + 1) → Fin d) = Function.update (cnt c) i (cnt c i + 1) := by
  funext j
  unfold cnt
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ t : Fin r,
      (if (Fin.snoc c i : Fin (r + 1) → Fin d) t.castSucc = j then 1 else 0)
        = (if c t = j then 1 else 0) := by
    intro t; rw [Fin.snoc_castSucc]
  rw [Finset.sum_congr rfl fun t _ => h1 t, Fin.snoc_last]
  by_cases hij : j = i
  · subst hij
    rw [Function.update_self, if_pos rfl]
  · rw [Function.update_of_ne hij, if_neg (fun h => hij h.symm), add_zero]

/-- Appending one letter to a schedule. -/
def snocEquiv (r : ℕ) (d : ℕ) : ((Fin r → Fin d) × Fin d) ≃ (Fin (r + 1) → Fin d) where
  toFun p := Fin.snoc p.1 p.2
  invFun c := (fun t => c t.castSucc, c (Fin.last r))
  left_inv := by
    rintro ⟨c, i⟩
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  right_inv := by
    intro c
    exact Fin.snoc_init_self c

/-! ### The decomposition of the `r`-step kernel -/

/-- The `r`-step kernel of the lazy walk started at the origin is the average
over all `d^r` coordinate schedules of the product kernel.  This is the
formalized content of "realize a step of `Q` by choosing a coordinate uniformly
and taking a lazy step in it" (`orrw.tex`). -/
private theorem iterate_delta0_eq (hd : 0 < d) (r : ℕ) (x : Site d) :
    Q^[r] (delta0 : Site d → ℝ) x = (∑ c : Fin r → Fin d, K (cnt c) x) / (d : ℝ) ^ r := by
  induction r generalizing x with
  | zero =>
    have hu : (Finset.univ : Finset (Fin 0 → Fin d)) = {fun i => i.elim0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_univ _, fun c _ => ?_⟩
      funext t; exact t.elim0
    rw [Function.iterate_zero_apply, hu, Finset.sum_singleton, pow_zero, div_one,
      cnt_zero]
    unfold K delta0
    by_cases hx : x = 0
    · subst hx
      rw [if_pos rfl]
      symm
      exact Finset.prod_eq_one fun i _ => by rw [P1_zero_step]; simp
    · rw [if_neg hx]
      obtain ⟨i, hi⟩ : ∃ i : Fin d, x i ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hx (funext hc)
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [P1_zero_step, if_neg hi]
  | succ r ih =>
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hstep : ∀ y : Site d, Q^[r] (delta0 : Site d → ℝ) y
        = (∑ c : Fin r → Fin d, K (cnt c) y) / (d : ℝ) ^ r := fun y => ih y
    rw [Function.iterate_succ_apply', Q, hstep x]
    have hsum : ∀ a : Dir d, Q^[r] (delta0 : Site d → ℝ) (x + dirVec a)
        = (∑ c : Fin r → Fin d, K (cnt c) (x + dirVec a)) / (d : ℝ) ^ r :=
      fun a => hstep _
    rw [Finset.sum_congr rfl fun a _ => hsum a]
    have hdir : ∀ f : Dir d → ℝ, (∑ a : Dir d, f a)
        = ∑ i : Fin d, (f (i, true) + f (i, false)) := by
      intro f
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool]
    rw [hdir]
    have hL : ∑ i : Fin d, ((∑ c : Fin r → Fin d, K (cnt c) (x + dirVec ((i, true) : Dir d)))
          / (d : ℝ) ^ r
          + (∑ c : Fin r → Fin d, K (cnt c) (x + dirVec ((i, false) : Dir d))) / (d : ℝ) ^ r)
        = (∑ i : Fin d, ∑ c : Fin r → Fin d,
            (K (cnt c) (x + dirVec ((i, true) : Dir d))
              + K (cnt c) (x + dirVec ((i, false) : Dir d)))) / (d : ℝ) ^ r := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_add_distrib, ← add_div]
    rw [hL]
    have hexpand : ∀ i : Fin d,
        ∑ c : Fin r → Fin d, K (Function.update (cnt c) i (cnt c i + 1)) x
          = (∑ c : Fin r → Fin d, K (cnt c) x) / 2
            + (∑ c : Fin r → Fin d, (K (cnt c) (x + dirVec ((i, true) : Dir d))
                + K (cnt c) (x + dirVec ((i, false) : Dir d)))) / 4 := by
      intro i
      have hpt : ∀ c : Fin r → Fin d, K (Function.update (cnt c) i (cnt c i + 1)) x
          = K (cnt c) x / 2
            + (K (cnt c) (x + dirVec ((i, true) : Dir d))
              + K (cnt c) (x + dirVec ((i, false) : Dir d))) / 4 := by
        intro c; rw [K_bump]; ring
      rw [Finset.sum_congr rfl fun c _ => hpt c, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.sum_div]
    have hR : ∑ i : Fin d, ∑ c : Fin r → Fin d,
          K (Function.update (cnt c) i (cnt c i + 1)) x
        = (d : ℝ) * (∑ c : Fin r → Fin d, K (cnt c) x) / 2
          + (∑ i : Fin d, ∑ c : Fin r → Fin d,
              (K (cnt c) (x + dirVec ((i, true) : Dir d))
                + K (cnt c) (x + dirVec ((i, false) : Dir d)))) / 4 := by
      rw [Finset.sum_congr rfl fun i _ => hexpand i, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.sum_div]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hre : ∑ c' : Fin (r + 1) → Fin d, K (cnt c') x
        = ∑ i : Fin d, ∑ c : Fin r → Fin d,
            K (Function.update (cnt c) i (cnt c i + 1)) x := by
      rw [← (snocEquiv r d).sum_comp (fun c' => K (cnt c') x), Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
      show K (cnt (Fin.snoc c i : Fin (r + 1) → Fin d)) x = _
      rw [cnt_snoc]
    rw [hre, hR]
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdR
    have hpne : ((d : ℝ)) ^ r ≠ 0 := pow_ne_zero _ hdne
    field_simp [hdne,hpne]
    ring

end TongWorld.LatticeWalk

/- Original module: LatticeProb/Walk/SimpleRandomWalkKernels/SRWDecomp.lean -/
/-
The coordinate decomposition of the simple random walk on `ℤ^d`.

One step of the simple walk picks a coordinate uniformly at random and then
takes a nearest-neighbour step in that coordinate, moving either way with
probability `1/2`.  Iterating, the `r`-step kernel started at the origin is the
average over all `d^r` coordinate schedules `c : Fin r → Fin d` of the product
kernel `∏_i s_{N_i(c)}(x_i)`, where `N_i(c)` counts the times at which `c`
selects coordinate `i` and `s_n` is the one-dimensional simple walk kernel.
That is `TongWorld.LatticeWalk.srwHeat_eq_sched` below.

This mirrors `TongWorld.LatticeWalk.iterate_delta0_eq` of `TongWorld.LatticeWalk/Walk/SimpleRandomWalkKernels/Decomp.lean`,
which does the same for the lazy walk.  The only difference is the one-step
identity: the lazy walk keeps a holding term of weight `1/2`, while here the two
neighbours carry weight `1/2` each and there is no holding term.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TongWorld.LatticeWalk

open Finset

variable {d : ℕ}

/-! ### The one-dimensional kernel -/

/-- The one-dimensional simple random walk kernel. -/
noncomputable def S1 (n : ℕ) (k : ℤ) : ℝ := srwHeat 1 n ![k]

/-- A one-entry site vanishes exactly when its entry does, the identification
that turns the origin indicator on `Site 1` into an indicator on `ℤ`. -/
private lemma vecCons_eq_zero_iff (k : ℤ) : (![k] : Site 1) = 0 ↔ k = 0 := by
  constructor
  · intro h
    simpa using congrFun h 0
  · rintro rfl
    funext i
    simp

/-- At time zero the one-dimensional kernel is the indicator of the origin. -/
private lemma S1_zero (k : ℤ) : S1 0 k = if k = 0 then 1 else 0 := by
  rw [S1, srwHeat_zero]
  by_cases hk : k = 0
  · rw [if_pos hk, if_pos ((vecCons_eq_zero_iff k).mpr hk)]
  · rw [if_neg hk, if_neg (fun h => hk ((vecCons_eq_zero_iff k).mp h))]

/-- The one-dimensional kernel satisfies the nearest-neighbour recursion. -/
private lemma S1_succ (n : ℕ) (k : ℤ) : S1 (n + 1) k = (S1 n (k - 1) + S1 n (k + 1)) / 2 :=
  srwHeat_one_succ n k

/-- The one-dimensional kernel is nonnegative, being a transition probability. -/
private lemma S1_nonneg (n : ℕ) (k : ℤ) : 0 ≤ S1 n k := srwHeat_nonneg n ![k]

/-! ### The product kernel -/

/-- The product of one-dimensional simple walk kernels, coordinate `i` run for
`n i` steps. -/
noncomputable def KS (n : Fin d → ℕ) (x : Site d) : ℝ := ∏ i, S1 (n i) (x i)

/-- The product kernel assigns nonnegative weight to every site, the positivity
fact needed when reading estimates off the schedule formula. -/
private lemma KS_nonneg (n : Fin d → ℕ) (x : Site d) : 0 ≤ KS n x :=
  Finset.prod_nonneg fun _ _ => S1_nonneg _ _

/-- Running no coordinate at all leaves the indicator of the origin: a product
of indicators is the indicator of the conjunction. -/
private lemma KS_zero_fun (x : Site d) : KS (fun _ => 0) x = if x = 0 then 1 else 0 := by
  unfold KS
  by_cases hx : x = 0
  · subst hx
    rw [if_pos rfl]
    exact Finset.prod_eq_one fun i _ => by rw [S1_zero]; simp
  · rw [if_neg hx]
    obtain ⟨i, hi⟩ : ∃ i : Fin d, x i ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hx (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [S1_zero, if_neg hi])

/-- Splits the product kernel into its `i`-th factor and the product over the
remaining coordinates. -/
private lemma KS_eq_mul_erase (n : Fin d → ℕ) (x : Site d) (i : Fin d) :
    KS n x = S1 (n i) (x i) * ∏ j ∈ Finset.univ.erase i, S1 (n j) (x j) :=
  (Finset.mul_prod_erase Finset.univ (fun j => S1 (n j) (x j)) (Finset.mem_univ i)).symm

/-- Shifting the site by a positive unit step along coordinate `i` changes only
the `i`-th factor of the product kernel. -/
private lemma KS_shift_pos (n : Fin d → ℕ) (x : Site d) (i : Fin d) :
    KS n (x + dirVec ((i, true) : Dir d))
      = S1 (n i) (x i + 1) * ∏ j ∈ Finset.univ.erase i, S1 (n j) (x j) := by
  rw [KS_eq_mul_erase n (x + dirVec ((i, true) : Dir d)) i, add_dirVec_true_apply, if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [add_dirVec_true_apply, if_neg (Finset.ne_of_mem_erase hj)]

/-- Shifting the site by a negative unit step along coordinate `i` changes only
the `i`-th factor of the product kernel. -/
private lemma KS_shift_neg (n : Fin d → ℕ) (x : Site d) (i : Fin d) :
    KS n (x + dirVec ((i, false) : Dir d))
      = S1 (n i) (x i - 1) * ∏ j ∈ Finset.univ.erase i, S1 (n j) (x j) := by
  rw [KS_eq_mul_erase n (x + dirVec ((i, false) : Dir d)) i, add_dirVec_false_apply,
    if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [add_dirVec_false_apply, if_neg (Finset.ne_of_mem_erase hj)]

/-- One simple step in coordinate `i` advances the `i`-th factor of the product
kernel by one.  Unlike the lazy walk there is no holding term: the two
neighbours carry weight `1/2` each.  This is the operator identity behind
`TongWorld.LatticeWalk.srwHeat_eq_sched`. -/
private lemma KS_bump (n : Fin d → ℕ) (x : Site d) (i : Fin d) :
    KS (Function.update n i (n i + 1)) x
      = (KS n (x + dirVec (i, true)) + KS n (x + dirVec (i, false))) / 2 := by
  rw [KS_eq_mul_erase _ x i, KS_shift_pos, KS_shift_neg]
  simp only [Function.update_self]
  have herase : ∀ j ∈ Finset.univ.erase i,
      S1 (Function.update n i (n i + 1) j) (x j) = S1 (n j) (x j) := by
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.prod_congr rfl herase, S1_succ]
  ring

/-! ### The decomposition of the `r`-step kernel -/

/-- **The coordinate-schedule decomposition of the simple random walk.**  The
`r`-step kernel started at the origin is the average over all `d^r` coordinate
schedules of the product kernel attached to the step counts of the schedule. -/
private theorem srwHeat_eq_sched {d : ℕ} (hd : 0 < d) (r : ℕ) (x : Site d) :
    srwHeat d r x = (∑ c : Fin r → Fin d, KS (cnt c) x) / (d : ℝ) ^ r := by
  induction r generalizing x with
  | zero =>
    have hu : (Finset.univ : Finset (Fin 0 → Fin d)) = {fun i => i.elim0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_univ _, fun c _ => ?_⟩
      funext t; exact t.elim0
    rw [hu, Finset.sum_singleton, pow_zero, div_one, cnt_zero, srwHeat_zero, KS_zero_fun]
  | succ r ih =>
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [srwHeat_succ_eq_sum_dir]
    have hsum : ∀ a : Dir d, srwHeat d r (x + dirVec a)
        = (∑ c : Fin r → Fin d, KS (cnt c) (x + dirVec a)) / (d : ℝ) ^ r :=
      fun a => ih _
    rw [Finset.sum_congr rfl fun a _ => hsum a]
    have hdir : ∀ f : Dir d → ℝ, (∑ a : Dir d, f a)
        = ∑ i : Fin d, (f (i, true) + f (i, false)) := by
      intro f
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool]
    rw [hdir]
    have hL : ∑ i : Fin d, ((∑ c : Fin r → Fin d, KS (cnt c) (x + dirVec ((i, true) : Dir d)))
          / (d : ℝ) ^ r
          + (∑ c : Fin r → Fin d, KS (cnt c) (x + dirVec ((i, false) : Dir d))) / (d : ℝ) ^ r)
        = (∑ i : Fin d, ∑ c : Fin r → Fin d,
            (KS (cnt c) (x + dirVec ((i, true) : Dir d))
              + KS (cnt c) (x + dirVec ((i, false) : Dir d)))) / (d : ℝ) ^ r := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_add_distrib, ← add_div]
    rw [hL]
    have hre : ∑ c' : Fin (r + 1) → Fin d, KS (cnt c') x
        = ∑ i : Fin d, ∑ c : Fin r → Fin d,
            KS (Function.update (cnt c) i (cnt c i + 1)) x := by
      rw [← (snocEquiv r d).sum_comp (fun c' => KS (cnt c') x), Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
      show KS (cnt (Fin.snoc c i : Fin (r + 1) → Fin d)) x = _
      rw [cnt_snoc]
    have hR : ∑ i : Fin d, ∑ c : Fin r → Fin d,
          KS (Function.update (cnt c) i (cnt c i + 1)) x
        = (∑ i : Fin d, ∑ c : Fin r → Fin d,
            (KS (cnt c) (x + dirVec ((i, true) : Dir d))
              + KS (cnt c) (x + dirVec ((i, false) : Dir d)))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun c _ => KS_bump _ _ _
    rw [hre, hR]
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdR
    have hpne : ((d : ℝ)) ^ r ≠ 0 := pow_ne_zero _ hdne
    field_simp [hdne,hpne]
    ring
    exact Or.inl True.intro

end TongWorld.LatticeWalk

/- Original module: LatticeProb/Walk/SimpleRandomWalkKernels/SRWOneDim.lean -/
/-
The one-dimensional simple random walk kernel against the lazy one.

Two steps of the simple walk on `ℤ` make one step of the lazy walk on `2ℤ`:
the pair of increments `±1, ±1` sums to `0` with probability `1/2` and to `±2`
with probability `1/4` each.  So the simple kernel at an even time and an even
site is the lazy kernel of `TongWorld.LatticeWalk/Walk/SimpleRandomWalkKernels/OneDim.lean`, and every bound
proved there transfers.  The consequence recorded here is the sup bound
`P^n(0, k) ≤ √2 / √(n+1)`, which has no parity restriction because at the times
and sites where the parity fails the kernel is zero.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TongWorld.LatticeWalk

open Finset

/-- The `ℓ¹` norm of a one-dimensional site is the absolute value. -/
private theorem graphNorm_one (a : ℤ) : graphNorm (![a] : Site 1) = a.natAbs := by
  simp [graphNorm]

/-- The simple walk at an even time and an even site is the lazy walk. -/
private theorem srwHeat_one_two_mul (m : ℕ) (k : ℤ) :
    srwHeat 1 (2 * m) ![2 * k] = P1 m k := by
  induction m generalizing k with
  | zero =>
      rw [P1_zero_step]
      simp only [Nat.mul_zero]
      by_cases hk : k = 0
      · subst hk
        norm_num
        funext i
        exact i.elim0
      · rw [if_neg hk, srwHeat_zero, if_neg]
        intro hc
        apply hk
        have : (![2 * k] : Site 1) 0 = (0 : Site 1) 0 := by rw [hc]
        simp at this
        omega
  | succ m ih =>
      have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
      rw [hstep, srwHeat_one_succ, srwHeat_one_succ, srwHeat_one_succ]
      have e1 : 2 * k - 1 - 1 = 2 * (k - 1) := by ring
      have e2 : 2 * k - 1 + 1 = 2 * k := by ring
      have e3 : 2 * k + 1 - 1 = 2 * k := by ring
      have e4 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [e1, e2, e3, e4, ih, ih, ih]
      rw [P1_succ]
      ring

/-- At an even time the kernel is bounded by the peak of the lazy kernel. -/
private theorem srwHeat_one_even_le (m : ℕ) (j : ℤ) :
    srwHeat 1 (2 * m) ![j] ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
  rcases Int.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hj : j = 2 * k := by omega
    subst hj
    calc srwHeat 1 (2 * m) ![2 * k] = P1 m k := srwHeat_one_two_mul m k
      _ ≤ P1 m 0 := P1_le_max m k
      _ ≤ 1 / Real.sqrt ((m : ℝ) + 1) := P1_zero_le_inv_sqrt m
  · have hzero : srwHeat 1 (2 * m) ![j] = 0 := by
      refine srwHeat_eq_zero_of_parity ?_
      rw [graphNorm_one]
      have hpar : ((j.natAbs : ℕ) : ZMod 2) = 1 := by
        rw [natAbs_cast_zmod, hk]
        push_cast
        ring_nf
        rw [show ((2 : ZMod 2)) = 0 by decide]
        ring
      have hpar2 : (((2 * m : ℕ)) : ZMod 2) = 0 := by
        push_cast
        rw [show ((2 : ZMod 2)) = 0 by decide]
        ring
      rw [hpar, hpar2]
      decide
    rw [hzero]
    positivity

/-- The sup bound on the one-dimensional simple kernel. -/
private theorem srwHeat_one_le (n : ℕ) (j : ℤ) :
    srwHeat 1 n ![j] ≤ Real.sqrt 2 / Real.sqrt ((n : ℝ) + 1) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn : n = 2 * m := by omega
    subst hn
    refine le_trans (srwHeat_one_even_le m j) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : Real.sqrt (((2 * m : ℕ) : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      push_cast
      ring_nf
      linarith
    linarith
  · have hn : n = 2 * m + 1 := by omega
    subst hn
    rw [srwHeat_one_succ]
    have hb1 := srwHeat_one_even_le m (j - 1)
    have hb2 := srwHeat_one_even_le m (j + 1)
    have hval : Real.sqrt 2 / Real.sqrt (((2 * m + 1 : ℕ) : ℝ) + 1)
        = 1 / Real.sqrt ((m : ℝ) + 1) := by
      have h2 : (((2 * m + 1 : ℕ) : ℝ) + 1) = 2 * ((m : ℝ) + 1) := by push_cast; ring
      rw [h2, Real.sqrt_mul (by norm_num)]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [hval]
    linarith


/-! ### The binomial form of the one-dimensional kernel -/

/-- **The one-dimensional kernel is the binomial law.**  A path of `a + b` steps
ending at `a - b` takes `a` steps to the right and `b` to the left, and there are
`C(a+b, a)` such paths out of `2^{a+b}`. -/
private theorem srwHeat_one_binom : ∀ (n a b : ℕ), a + b = n →
    srwHeat 1 n ![(a : ℤ) - (b : ℤ)] = (Nat.choose n a : ℝ) / 2 ^ n := by
  intro n
  induction n with
  | zero =>
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      have hz : (![(0 : ℤ)] : Site 1) = 0 := by funext i; fin_cases i; rfl
      simp only [Nat.cast_zero, sub_zero]
      rw [hz, srwHeat_zero, if_pos rfl]
      norm_num
  | succ n ih =>
      intro a b hab
      rcases a with _ | a
      · have hb : b = n + 1 := by omega
        subst hb
        rw [show ((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = -((n : ℤ) + 1) by push_cast; ring,
          srwHeat_one_succ]
        rw [show -((n : ℤ) + 1) - 1 = -((n : ℤ) + 2) by ring,
          show -((n : ℤ) + 1) + 1 = ((0 : ℕ) : ℤ) - ((n : ℕ) : ℤ) by push_cast; ring]
        rw [srwHeat_eq_zero_of_lt (d := 1) (j := n) (x := (![-((n : ℤ) + 2)] : Site 1)) (by
          rw [graphNorm_one]; omega), ih 0 n (by omega)]
        rw [Nat.choose_zero_right, Nat.choose_zero_right, pow_succ]
        push_cast
        ring
      · rcases b with _ | b
        · have ha : a = n := by omega
          subst ha
          rw [show ((a + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = (a : ℤ) + 1 by push_cast; ring,
            srwHeat_one_succ]
          rw [show (a : ℤ) + 1 - 1 = ((a : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by push_cast; ring,
            show (a : ℤ) + 1 + 1 = (a : ℤ) + 2 by ring]
          rw [srwHeat_eq_zero_of_lt (d := 1) (j := a) (x := (![(a : ℤ) + 2] : Site 1)) (by
            rw [graphNorm_one]; omega), ih a 0 (by omega)]
          rw [Nat.choose_self, Nat.choose_self, pow_succ]
          push_cast
          ring
        · rw [srwHeat_one_succ]
          rw [show ((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) - 1
                = ((a : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) by push_cast; ring,
            show ((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) + 1
                = ((a + 1 : ℕ) : ℤ) - ((b : ℕ) : ℤ) by push_cast; ring]
          rw [ih a (b + 1) (by omega), ih (a + 1) b (by omega), Nat.choose_succ_succ' n a]
          push_cast
          rw [pow_succ]
          ring

end TongWorld.LatticeWalk

/- Original module: LatticeProb/Walk/SimpleRandomWalkKernels/LazyBox.lean -/
/-
Sums of the product kernel over a box, and the two per-step estimates of
the Green-function bounds that follow from them.

Everything in Section 8 is supported in a finite originBox, so a sum "over all of
`ℤ^d`" is a `Finset` sum over `TongWorld.LatticeWalk.originBox d L` for any `L` large enough, and the
product structure of `TongWorld.LatticeWalk.K` turns it into a product of one-dimensional sums
(`Finset.prod_univ_sum`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TongWorld.LatticeWalk

open Finset

variable {d : ℕ}

private lemma cnt_le_box {r : ℕ} (c : Fin r → Fin d) (i : Fin d) : cnt c i ≤ r := by
  unfold cnt
  calc ∑ t : Fin r, (if c t = i then 1 else 0)
      ≤ ∑ _t : Fin r, 1 := Finset.sum_le_sum fun t _ => by split <;> omega
    _ = r := by simp

/-- Identifies the sum of the product kernel over a finite originBox with a product of one-dimensional sums, the reduction underlying the per-step estimates in Section 8. -/
private lemma originBox_eq (d L : ℕ) :
    originBox d L = Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(L : ℤ)) (L : ℤ)) := rfl

/-! ### The product kernel is a probability distribution -/

/-- The product kernel vanishes at any site outside the box, so sums over all of ℤ^d can be replaced by finite sums over the box. -/
private lemma K_eq_zero_of_notMem_box {L : ℕ} {n : Fin d → ℕ} (h : ∀ i, n i ≤ L) {x : Site d}
    (hx : x ∉ originBox d L) : K n x = 0 := by
  obtain ⟨i, hi⟩ := exists_of_notMem_box hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  refine P1_eq_zero (lt_of_le_of_lt ?_ hi)
  exact_mod_cast h i

/-- Upper-bounds the total weight of the product kernel over a finite originBox by a product of one-dimensional sums, giving the constant behind the per-step estimates in the proof of the green lemma. -/
private lemma sum_K_box {L : ℕ} (n : Fin d → ℕ) (h : ∀ i, n i ≤ L) :
    ∑ x ∈ originBox d L, K n x = 1 := by
  rw [originBox_eq]
  simp only [K]
  rw [← Finset.prod_univ_sum (fun _ : Fin d => Finset.Icc (-(L : ℤ)) (L : ℤ))
    (fun (i : Fin d) (k : ℤ) => P1 (n i) k)]
  exact Finset.prod_eq_one fun i _ => sum_P1_Icc (h i)

/-! ### The gradient of the product kernel -/

/-- The product kernel changes between adjacent sites only through the one-dimensional factor in the direction of the step, reducing the difference to a single coordinate potential. -/
private lemma abs_diff_K_eq {n : Fin d → ℕ} (x : Site d) (i₀ : Fin d) :
    |K n (x + dirVec ((i₀, true) : Dir d)) - K n x|
      = |P1 (n i₀) (x i₀ + 1) - P1 (n i₀) (x i₀)|
        * ∏ j ∈ Finset.univ.erase i₀, P1 (n j) (x j) := by
  rw [K_shift_pos, K_eq_mul_erase n x i₀, ← sub_mul, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun j _ => P1_nonneg _ _)]

/-- Bounds the sum of the absolute value of the product kernel over a finite originBox, providing the finite-volume estimate underlying the per-step bounds in the proof of the green function lemma. -/
private lemma sum_abs_diff_K_box {L : ℕ} (n : Fin d → ℕ) (i₀ : Fin d) (h : ∀ i, n i + 1 ≤ L) :
    ∑ x ∈ originBox d L, |K n (x + dirVec ((i₀, true) : Dir d)) - K n x| = 2 * P1 (n i₀) 0 := by
  classical
  let f : (i : Fin d) → ℤ → ℝ := fun i k =>
    if i = i₀ then |P1 (n i) (k + 1) - P1 (n i) k| else P1 (n i) k
  have hf0 : ∀ k : ℤ, f i₀ k = |P1 (n i₀) (k + 1) - P1 (n i₀) k| := fun _ => if_pos rfl
  have hfn : ∀ i : Fin d, i ≠ i₀ → ∀ k : ℤ, f i k = P1 (n i) k := fun _ hi _ => if_neg hi
  have hpt : ∀ x : Site d,
      |K n (x + dirVec ((i₀, true) : Dir d)) - K n x| = ∏ i, f i (x i) := by
    intro x
    rw [abs_diff_K_eq x i₀,
      ← Finset.mul_prod_erase Finset.univ (fun i => f i (x i)) (Finset.mem_univ i₀), hf0]
    congr 1
    exact (Finset.prod_congr rfl fun j hj => hfn j (Finset.ne_of_mem_erase hj) (x j)).symm
  rw [Finset.sum_congr rfl fun x _ => hpt x, originBox_eq,
    ← Finset.prod_univ_sum (fun _ : Fin d => Finset.Icc (-(L : ℤ)) (L : ℤ)) f,
    ← Finset.mul_prod_erase Finset.univ
      (fun i => ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), f i k) (Finset.mem_univ i₀)]
  have h0 : ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), f i₀ k = 2 * P1 (n i₀) 0 := by
    rw [Finset.sum_congr rfl fun k _ => hf0 k]
    exact sum_abs_diff_P1_Icc (h i₀)
  have h1 : ∀ i ∈ Finset.univ.erase i₀,
      ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), f i k = 1 := by
    intro i hi
    rw [Finset.sum_congr rfl fun k _ => hfn i (Finset.ne_of_mem_erase hi) k]
    exact sum_P1_Icc (le_trans (Nat.le_succ _) (h i))
  rw [h0, Finset.prod_congr rfl h1, Finset.prod_const_one, mul_one]

/-! ### The two per-step estimates -/

/-- The `r`-step kernel is bounded by the schedule average of `∏_i (N_i+1)^{-1/2}`. -/
private lemma iterate_delta0_le_sched (hd : 0 < d) (r : ℕ) (x : Site d) :
    Q^[r] (delta0 : Site d → ℝ) x
      ≤ (∑ c : Fin r → Fin d, ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)) / (d : ℝ) ^ r := by
  have hdR : (0 : ℝ) < (d : ℝ) ^ r := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  rw [iterate_delta0_eq hd r x, div_le_div_iff_of_pos_right hdR]
  refine Finset.sum_le_sum fun c _ => ?_
  refine Finset.prod_le_prod (fun i _ => P1_nonneg _ _) fun i _ => ?_
  exact le_trans (P1_le_max _ _) (P1_zero_le_inv_sqrt _)

/-- The total variation of the `r`-step kernel along one coordinate, over a box
large enough to contain its support. -/
private lemma sum_box_abs_diff_iterate (hd : 0 < d) {r L : ℕ} (hrL : r + 1 ≤ L) (i₀ : Fin d) :
    ∑ x ∈ originBox d L, |Q^[r] (delta0 : Site d → ℝ) (x + dirVec ((i₀, true) : Dir d))
        - Q^[r] (delta0 : Site d → ℝ) x|
      ≤ (∑ c : Fin r → Fin d, 2 * P1 (cnt c i₀) 0) / (d : ℝ) ^ r := by
  have hdR : (0 : ℝ) < (d : ℝ) ^ r := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  have hbound : ∀ x : Site d,
      |Q^[r] (delta0 : Site d → ℝ) (x + dirVec ((i₀, true) : Dir d))
          - Q^[r] (delta0 : Site d → ℝ) x|
        ≤ (∑ c : Fin r → Fin d,
            |K (cnt c) (x + dirVec ((i₀, true) : Dir d)) - K (cnt c) x|) / (d : ℝ) ^ r := by
    intro x
    rw [iterate_delta0_eq hd r _, iterate_delta0_eq hd r x, div_sub_div_same, abs_div,
      abs_of_pos hdR, div_le_div_iff_of_pos_right hdR, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  refine le_trans (Finset.sum_le_sum fun x _ => hbound x) ?_
  rw [← Finset.sum_div, Finset.sum_comm]
  refine (div_le_div_iff_of_pos_right hdR).mpr ?_
  refine le_of_eq (Finset.sum_congr rfl fun c _ => ?_)
  exact sum_abs_diff_K_box (cnt c) i₀ fun i => by
    have := cnt_le_box c i
    omega

end TongWorld.LatticeWalk

/- Original module: LatticeProb/Walk/SimpleRandomWalkKernels/Moment.lean -/
/-
Moments of the number of updates of one coordinate.

`orrw.tex`: conditionally on how often each coordinate is updated the
coordinates are independent, and the number `N_i` of updates of coordinate `i`
in `r` steps is binomial with parameters `r` and `1/d`.  The paper uses the
exact identity `E(N_i+1)^{-1} = (1 - (1-1/d)^{r+1}) d/(r+1) ≤ d/(r+1)`.

Under the schedule representation of `ORRW/Support/LazyDecomp.lean` the law of
`N_i` is the uniform measure on `Fin r → Fin d` pushed forward by `cnt · i`, so
all of this is unnormalized counting: the statements below are sums over the
`d^r` schedules, not expectations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TongWorld.LatticeWalk

open Finset

variable {d : ℕ}

/-- Bounds the number of updates of a coordinate by the total number of steps of the walk. -/
private lemma cnt_le {r : ℕ} (c : Fin r → Fin d) (i : Fin d) : cnt c i ≤ r := by
  unfold cnt
  calc ∑ t : Fin r, (if c t = i then 1 else 0) ≤ ∑ _t : Fin r, 1 :=
        Finset.sum_le_sum fun _ _ => by split <;> simp
    _ = r := by simp

/-- `∑_c u^{N_i(c)} = (u + d - 1)^r`: each of the `r` steps contributes `u` if it
selects coordinate `i` and `1` otherwise. -/
private theorem sum_pow_cnt (r : ℕ) (i : Fin d) (u : ℝ) :
    ∑ c : Fin r → Fin d, u ^ (cnt c i) = (u + ((d : ℝ) - 1)) ^ r := by
  -- Each schedule contributes a product over the `r` steps, with `u` at the steps
  -- that select `i`; the number of such steps is `cnt c i`.
  have hA : ∀ c : Fin r → Fin d, ∏ t : Fin r, (if c t = i then u else 1) = u ^ (cnt c i) := by
    intro c
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.card_filter]
    rfl
  -- One step contributes `u` from the coordinate `i` and `1` from each of the other `d - 1`.
  have hC : ∑ j : Fin d, (if j = i then u else 1) = u + ((d : ℝ) - 1) := by
    have h : ∀ j : Fin d, (if j = i then u else 1) = 1 + (if j = i then u - 1 else 0) := by
      intro j; split <;> ring
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  -- Expanding the `r`-th power of the one-step sum enumerates the schedules.
  rw [← hC, Fintype.sum_pow (fun j : Fin d => (if j = i then u else 1)) r]
  exact Finset.sum_congr rfl fun c _ => (hA c).symm

/-- The paper's `E(N_i+1)^{-1} ≤ d/(r+1)` (`orrw.tex`), unnormalized. -/
private theorem sum_inv_cnt_succ_le (r : ℕ) (i : Fin d) :
    ∑ c : Fin r → Fin d, (1 : ℝ) / ((cnt c i : ℝ) + 1) ≤ (d : ℝ) ^ (r + 1) / ((r : ℝ) + 1) := by
  -- `Fin d` is inhabited by `i`, so `d ≥ 1`.
  have hd : 0 < d := i.pos
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- `1/(n+1) = ∫_0^1 x^n` turns the reciprocal into a moment, which `sum_pow_cnt` evaluates.
  have hint : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) = ∫ x in (0:ℝ)..1, x ^ n := by
    intro n
    rw [integral_pow]
    simp
  have hfun : (fun x : ℝ => ∑ c : Fin r → Fin d, x ^ (cnt c i))
      = fun x : ℝ => (x + ((d : ℝ) - 1)) ^ r := funext fun x => sum_pow_cnt r i x
  have hsum : ∑ c : Fin r → Fin d, (1 : ℝ) / ((cnt c i : ℝ) + 1)
      = ∫ x in (0:ℝ)..1, (x + ((d : ℝ) - 1)) ^ r := by
    rw [Finset.sum_congr rfl fun c _ => hint (cnt c i),
      ← intervalIntegral.integral_finset_sum
        (fun c (_ : c ∈ (Finset.univ : Finset (Fin r → Fin d))) =>
          (continuous_pow (cnt c i)).intervalIntegrable (0:ℝ) 1),
      hfun]
  have h0 : (0 : ℝ) + ((d : ℝ) - 1) = (d : ℝ) - 1 := by ring
  have h1 : (1 : ℝ) + ((d : ℝ) - 1) = (d : ℝ) := by ring
  have hcomp : (∫ x in (0:ℝ)..1, (x + ((d : ℝ) - 1)) ^ r)
      = ((d : ℝ) ^ (r + 1) - ((d : ℝ) - 1) ^ (r + 1)) / ((r : ℝ) + 1) := by
    rw [intervalIntegral.integral_comp_add_right (f := fun x : ℝ => x ^ r) ((d : ℝ) - 1),
      h0, h1, integral_pow]
  rw [hsum, hcomp]
  -- Dropping the subtracted term is legitimate because `d ≥ 1`.
  have hnn : (0 : ℝ) ≤ ((d : ℝ) - 1) ^ (r + 1) := pow_nonneg (by linarith) _
  gcongr
  linarith

/-- A Chernoff bound for the number of updates of one coordinate:
`#{c : N_i(c) ≤ r/(4d)} ≤ d^r e^{-r/(4d)}`, in the form of a sum of indicators. -/
private theorem sum_indicator_cnt_le (hd : 0 < d) (r : ℕ) (i : Fin d) :
    ∑ c : Fin r → Fin d, (if cnt c i ≤ r / (4 * d) then (1 : ℝ) else 0)
      ≤ (d : ℝ) ^ r * Real.exp (-(r : ℝ) / (4 * (d : ℝ))) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdR
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set a : ℕ := r / (4 * d) with ha
  have hrw : ∀ n : ℕ, Real.exp (a : ℝ) * Real.exp (-1) ^ n = Real.exp ((a : ℝ) - (n : ℝ)) := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  -- Markov's inequality for the exponential moment: the indicator of `N_i ≤ a` is at most
  -- `e^{a - N_i}`, since that exponent is nonnegative exactly on the indicated event.
  have hpt : ∀ c : Fin r → Fin d,
      (if cnt c i ≤ a then (1 : ℝ) else 0) ≤ Real.exp (a : ℝ) * Real.exp (-1) ^ (cnt c i) := by
    intro c
    rw [hrw (cnt c i)]
    split
    · rename_i hle
      refine Real.one_le_exp ?_
      have : ((cnt c i : ℕ) : ℝ) ≤ ((a : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    · exact le_of_lt (Real.exp_pos _)
  have hstep1 : ∑ c : Fin r → Fin d, (if cnt c i ≤ a then (1 : ℝ) else 0)
      ≤ Real.exp (a : ℝ) * (Real.exp (-1) + ((d : ℝ) - 1)) ^ r := by
    calc ∑ c : Fin r → Fin d, (if cnt c i ≤ a then (1 : ℝ) else 0)
        ≤ ∑ c : Fin r → Fin d, Real.exp (a : ℝ) * Real.exp (-1) ^ (cnt c i) :=
          Finset.sum_le_sum fun c _ => hpt c
      _ = Real.exp (a : ℝ) * ∑ c : Fin r → Fin d, Real.exp (-1) ^ (cnt c i) := by
          rw [Finset.mul_sum]
      _ = Real.exp (a : ℝ) * (Real.exp (-1) + ((d : ℝ) - 1)) ^ r := by
          rw [sum_pow_cnt r i (Real.exp (-1))]
  -- `e^{-1} ≤ 1/2`, so the one-step factor loses `1/2` out of `d`.
  have hem1 : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hmul : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1)]
  have hbase_le : Real.exp (-1) + ((d : ℝ) - 1) ≤ (d : ℝ) * Real.exp (-(1 / (2 * (d : ℝ)))) := by
    have h2 : -(1 / (2 * (d : ℝ))) + 1 ≤ Real.exp (-(1 / (2 * (d : ℝ)))) :=
      Real.add_one_le_exp _
    have h3 : (d : ℝ) * (-(1 / (2 * (d : ℝ))) + 1) ≤ (d : ℝ) * Real.exp (-(1 / (2 * (d : ℝ)))) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hdR)
    have h4 : (d : ℝ) * (-(1 / (2 * (d : ℝ))) + 1) = (d : ℝ) - 1 / 2 := by
      field_simp
      ring
    linarith
  have hbase_nonneg : (0 : ℝ) ≤ Real.exp (-1) + ((d : ℝ) - 1) := by
    have := Real.exp_pos (-1)
    linarith
  have hpow : (Real.exp (-1) + ((d : ℝ) - 1)) ^ r
      ≤ ((d : ℝ) * Real.exp (-(1 / (2 * (d : ℝ))))) ^ r :=
    pow_le_pow_left₀ hbase_nonneg hbase_le r
  have hRHS : ((d : ℝ) * Real.exp (-(1 / (2 * (d : ℝ))))) ^ r
      = (d : ℝ) ^ r * Real.exp (-(r : ℝ) / (2 * (d : ℝ))) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1
    field_simp
  -- Natural division only shrinks: `a ≤ r/(4d)` over the reals.
  have haR : (a : ℝ) ≤ (r : ℝ) / (4 * (d : ℝ)) := by
    have h := Nat.cast_div_le (α := ℝ) (m := r) (n := 4 * d)
    rw [ha]
    push_cast at h ⊢
    exact h
  calc ∑ c : Fin r → Fin d, (if cnt c i ≤ a then (1 : ℝ) else 0)
      ≤ Real.exp (a : ℝ) * (Real.exp (-1) + ((d : ℝ) - 1)) ^ r := hstep1
    _ ≤ Real.exp (a : ℝ) * ((d : ℝ) ^ r * Real.exp (-(r : ℝ) / (2 * (d : ℝ)))) := by
        rw [← hRHS]
        exact mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.exp_pos _))
    _ = (d : ℝ) ^ r * Real.exp ((a : ℝ) + -(r : ℝ) / (2 * (d : ℝ))) := by
        rw [Real.exp_add]; ring
    _ ≤ (d : ℝ) ^ r * Real.exp (-(r : ℝ) / (4 * (d : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hq : -(r : ℝ) / (2 * (d : ℝ)) = -(2 * ((r : ℝ) / (4 * (d : ℝ)))) := by
          field_simp
          ring
        rw [hq, neg_div]
        linarith

end TongWorld.LatticeWalk

/- Original module: LatticeProb/Walk/SimpleRandomWalkKernels/Series.lean -/
/-
Elementary series bounds used to sum the pointwise estimates of `lem:green`
over `0 ≤ r < R`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TongWorld.LatticeWalk

open Finset

/-- Telescoping step behind `sum_inv_sqrt_le`: since `√(n+1) - √n = 1/(√(n+1) + √n)`,
one has `(n+1)^{-1/2} ≤ 2√(n+1) - 2√n`. -/
private lemma inv_sqrt_step (n : ℕ) :
    (1 : ℝ) / Real.sqrt ((n : ℝ) + 1)
      ≤ 2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt (n : ℝ) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set s := Real.sqrt (n : ℝ) with hs_def
  set t := Real.sqrt ((n : ℝ) + 1) with ht_def
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn0
  have ht2 : t ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have ht0 : 0 < t := by
    rw [ht_def]; exact Real.sqrt_pos.mpr (by linarith)
  rw [div_le_iff₀ ht0]
  nlinarith [sq_nonneg (t - s)]

/-- `∑_{r<R} (r+1)^{-1/2} ≤ 2√R` (`orrw.tex`). -/
private lemma sum_inv_sqrt_le (R : ℕ) :
    ∑ r ∈ Finset.range R, (1 : ℝ) / Real.sqrt ((r : ℝ) + 1) ≤ 2 * Real.sqrt (R : ℝ) := by
  induction R with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have h := inv_sqrt_step n
    linarith

/-- The rpow exponent `-3/2` written multiplicatively. -/
private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 : ℝ) / 2) = (x * Real.sqrt x)⁻¹ := by
  rw [neg_div, Real.rpow_neg hx.le, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
    Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Telescoping step behind `sum_rpow_three_halves_le`: for `n ≥ 1`,
`(n+1)^{-3/2} ≤ 2n^{-1/2} - 2(n+1)^{-1/2}`. -/
private lemma rpow_step (n : ℕ) (hn : 1 ≤ n) :
    (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))⁻¹
      ≤ 2 / Real.sqrt (n : ℝ) - 2 / Real.sqrt ((n : ℝ) + 1) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set s := Real.sqrt (n : ℝ) with hs_def
  set t := Real.sqrt ((n : ℝ) + 1) with ht_def
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
  have ht2 : t ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.mpr hn0
  have ht0 : 0 < t := by rw [ht_def]; exact Real.sqrt_pos.mpr (by linarith)
  have hst : s ≤ t := by nlinarith [hs2, ht2, hs0, ht0]
  rw [← ht2, div_sub_div _ _ (ne_of_gt hs0) (ne_of_gt ht0), inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hsum : s * t ^ 2 + s ^ 2 * t ≤ 2 * t ^ 3 := by nlinarith [hst, hs0, ht0]
  have hC : (t - s) * (t + s) = 1 := by nlinarith [hs2, ht2]
  have hpos : 0 < t + s := by linarith
  have hexpand : (2 * (t - s) * t ^ 3 - s * t) * (t + s)
      = 2 * t ^ 3 * ((t - s) * (t + s)) - (s * t ^ 2 + s ^ 2 * t) := by ring
  have hmul : 0 ≤ (2 * (t - s) * t ^ 3 - s * t) * (t + s) := by
    rw [hexpand, hC]; linarith
  have hfin : (0 : ℝ) ≤ 2 * (t - s) * t ^ 3 - s * t :=
    le_of_mul_le_mul_right
      (by linarith : (0 : ℝ) * (t + s) ≤ (2 * (t - s) * t ^ 3 - s * t) * (t + s)) hpos
  linarith

/-- The telescoped form of `sum_rpow_three_halves_le`. -/
private lemma sum_rpow_aux (n : ℕ) :
    ∑ r ∈ Finset.Ico 1 (n + 1), ((r : ℝ) ^ (-(3 : ℝ) / 2)) ≤ 3 - 2 / Real.sqrt (n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      norm_num [Finset.sum_Ico_succ_top]
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, rpow_three_halves_eq (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have h := rpow_step m hm
      linarith

/-- `∑_{r=1}^{R-1} r^{-3/2} ≤ 3`, which is what makes `osc(g_R)` bounded for
`d ≥ 3`. -/
private lemma sum_rpow_three_halves_le (R : ℕ) :
    ∑ r ∈ Finset.Ico 1 R, ((r : ℝ) ^ (-(3 : ℝ) / 2)) ≤ 3 := by
  cases R with
  | zero => norm_num
  | succ n =>
    have h := sum_rpow_aux n
    have h2 : (0 : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := by positivity
    linarith

/-- Telescoping step behind `sum_inv_le_one_add_log`: for `n ≥ 1`,
`(n+1)^{-1} ≤ log(n+1) - log n`, since `log(n/(n+1)) ≤ n/(n+1) - 1`. -/
private lemma log_step (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hn0 hn1)
  rw [Real.log_div (ne_of_gt hn0) (ne_of_gt hn1)] at h
  have hkey : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
    field_simp
  rw [hkey] at h
  linarith

/-- The telescoped form of `sum_inv_le_one_add_log`. -/
private lemma sum_inv_aux (n : ℕ) :
    ∑ r ∈ Finset.Ico 1 (n + 1), ((r : ℝ))⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      norm_num [Finset.sum_Ico_succ_top]
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      have h := log_step m hm
      push_cast

      linarith

/-- `∑_{r=1}^{R-1} r^{-1} ≤ 1 + log R`, which is the source of the logarithm in
the `d = 2` case of `osc(g_R)`. -/
private lemma sum_inv_le_one_add_log (R : ℕ) :
    ∑ r ∈ Finset.Ico 1 R, ((r : ℝ))⁻¹ ≤ 1 + Real.log (R : ℝ) := by
  cases R with
  | zero => norm_num
  | succ n =>
    refine (sum_inv_aux n).trans ?_
    have hlog : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; norm_num
      · exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast Nat.le_succ n)
    linarith

end TongWorld.LatticeWalk

/- Original module: LatticeProb/Walk/SimpleRandomWalkKernels/GreenBounds.lean -/
/-
The three estimates for the lazy-walk Green function: sup, oscillation and total variation.

The sup bound is proved without Fourier analysis: the schedule decomposition
bounds `Q^r(0,x)` by the schedule average of
`∏_i (N_i+1)^{-1/2}`, and a Chernoff estimate for the multinomial counts shows that average is `O(r^{-d/2})`.  The
oscillation bound is that estimate summed over `0 ≤ r < R`.  The total variation
bound follows the source argument, with the constant `4 d^{3/2} √R` unchanged.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TongWorld.LatticeWalk

open Finset

variable {d : ℕ}

/-! ### The schedule average of `∏_i (N_i+1)^{-1/2}` -/

/-- Bound on the reciprocal of a coordinate count used in the multinomial Chernoff estimate behind the sup bound. -/
private lemma one_div_sqrt_cnt_le_one {r : ℕ} (c : Fin r → Fin d) (i : Fin d) :
    (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1) ≤ 1 := by
  have hge : (1 : ℝ) ≤ (cnt c i : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (cnt c i : ℝ) := Nat.cast_nonneg _
    linarith
  have h1 : (1 : ℝ) ≤ Real.sqrt ((cnt c i : ℝ) + 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt hge
  rw [div_le_one (by linarith)]
  exact h1

/-- Confirms the multinomial count factor in the schedule product is a positive weight, as needed for the sup and oscillation bounds on the Green kernel. -/
private lemma one_div_sqrt_cnt_nonneg {r : ℕ} (c : Fin r → Fin d) (i : Fin d) :
    (0 : ℝ) ≤ (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1) := by positivity

/-- Either some coordinate is updated at most `a` times, or every factor of the
product is at most `(a+2)^{-1/2}`. -/
private lemma sched_prod_bound {r : ℕ} (c : Fin r → Fin d) (a : ℕ) :
    ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)
      ≤ ((Real.sqrt ((a : ℝ) + 2))⁻¹) ^ d
        + ∑ i : Fin d, (if cnt c i ≤ a then (1 : ℝ) else 0) := by
  by_cases hex : ∃ i : Fin d, cnt c i ≤ a
  · obtain ⟨i₀, hi₀⟩ := hex
    have hone : (1 : ℝ) ≤ ∑ i : Fin d, (if cnt c i ≤ a then (1 : ℝ) else 0) := by
      calc (1 : ℝ) = (if cnt c i₀ ≤ a then (1 : ℝ) else 0) := by rw [if_pos hi₀]
        _ ≤ _ := Finset.single_le_sum (f := fun i => (if cnt c i ≤ a then (1 : ℝ) else 0))
              (fun i _ => by dsimp only; split <;> norm_num) (Finset.mem_univ i₀)
    have hprod : ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1) ≤ 1 := by
      calc ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)
          ≤ ∏ _i : Fin d, (1 : ℝ) :=
            Finset.prod_le_prod (fun i _ => one_div_sqrt_cnt_nonneg c i)
              (fun i _ => one_div_sqrt_cnt_le_one c i)
        _ = 1 := by simp
    have : (0 : ℝ) ≤ ((Real.sqrt ((a : ℝ) + 2))⁻¹) ^ d := by positivity
    linarith
  · push_neg at hex
    have hfac : ∀ i : Fin d,
        (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1) ≤ (Real.sqrt ((a : ℝ) + 2))⁻¹ := by
      intro i
      have ha : (a : ℝ) + 2 ≤ (cnt c i : ℝ) + 1 := by
        have : a + 1 ≤ cnt c i := hex i
        have : ((a : ℝ) + 1) ≤ (cnt c i : ℝ) := by exact_mod_cast this
        linarith
      have hpos : (0 : ℝ) < Real.sqrt ((a : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
      rw [one_div, inv_le_inv₀ (by positivity) hpos]
      exact Real.sqrt_le_sqrt ha
    have hsum : (0 : ℝ) ≤ ∑ i : Fin d, (if cnt c i ≤ a then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun i _ => by split <;> norm_num
    have hprod : ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)
        ≤ ((Real.sqrt ((a : ℝ) + 2))⁻¹) ^ d := by
      calc ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)
          ≤ ∏ _i : Fin d, (Real.sqrt ((a : ℝ) + 2))⁻¹ :=
            Finset.prod_le_prod (fun i _ => one_div_sqrt_cnt_nonneg c i) (fun i _ => hfac i)
        _ = ((Real.sqrt ((a : ℝ) + 2))⁻¹) ^ d := by simp
    linarith

/-! ### Real-power conversions

The statements use `Real.rpow`; the proofs below work with `Real.sqrt`
and natural powers, and these two lemmas are the only bridge needed. -/

/-- Technical rewrite lemma identifying a power of a natural number with the corresponding real exponentiation, used to state the three green-estimate bounds in the form needed here. -/
private lemma rpow_neg_half_eq (d R : ℕ) :
    (R : ℝ) ^ (-(d : ℝ) / 2) = ((Real.sqrt (R : ℝ)) ^ d)⁻¹ := by
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  have h1 : (Real.sqrt (R : ℝ)) ^ d = (R : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((R : ℝ) ^ ((1 : ℝ) / 2)) d,
      ← Real.rpow_mul hR0]
    congr 1
    ring
  rw [h1, ← Real.rpow_neg hR0]
  congr 1
  ring

/-- Rewrites d^{3/2} as d times its square root, the form in which the total variation constant 4 d^{3/2} √R is stated. -/
private lemma rpow_three_halves (d : ℕ) : (d : ℝ) ^ ((3 : ℝ) / 2) = (d : ℝ) * Real.sqrt (d : ℝ) := by
  have h0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by ring,
    Real.rpow_add_of_nonneg h0 (by norm_num) (by norm_num), Real.rpow_one]

/-! ### The constant -/

/-- The constant of the Green-function estimates, explicit. -/
noncomputable def greenConst (d : ℕ) : ℝ :=
  (Real.sqrt (4 * (d : ℝ))) ^ d + (d : ℝ) * (Nat.factorial d : ℝ) * (4 * (d : ℝ)) ^ d

/-- Confirms the Green constant is nonnegative, as needed when it appears as a lower bound on the walk's range weight. -/
private lemma greenConst_nonneg (d : ℕ) : 0 ≤ greenConst d := by
  unfold greenConst
  have h1 : (0 : ℝ) ≤ (Real.sqrt (4 * (d : ℝ))) ^ d := by positivity
  have h2 : (0 : ℝ) ≤ (d : ℝ) * (Nat.factorial d : ℝ) * (4 * (d : ℝ)) ^ d := by positivity
  linarith

/-! ### The sup bound -/

/-- Bounds the number of schedules of a given length, the combinatorial input needed to normalize the schedule average in the sup estimate. -/
private lemma card_sched (r : ℕ) :
    ((Finset.univ : Finset (Fin r → Fin d)).card : ℝ) = (d : ℝ) ^ r := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  ring

/-- The Chernoff step: the schedule average of `∏_i (N_i+1)^{-1/2}` splits into a
bulk term and `d` tail terms. -/
private lemma sched_sum_bound (hd : 0 < d) (R : ℕ) :
    ∑ c : Fin R → Fin d, ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)
      ≤ (d : ℝ) ^ R * ((Real.sqrt (((R / (4 * d) : ℕ) : ℝ) + 2))⁻¹) ^ d
        + (d : ℝ) * ((d : ℝ) ^ R * Real.exp (-(R : ℝ) / (4 * (d : ℝ)))) := by
  classical
  set a : ℕ := R / (4 * d) with ha
  have step1 : ∑ c : Fin R → Fin d, ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)
      ≤ ∑ c : Fin R → Fin d, (((Real.sqrt ((a : ℝ) + 2))⁻¹) ^ d
          + ∑ i : Fin d, (if cnt c i ≤ a then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum fun c _ => sched_prod_bound c a
  have step2 : ∑ c : Fin R → Fin d, (((Real.sqrt ((a : ℝ) + 2))⁻¹) ^ d
        + ∑ i : Fin d, (if cnt c i ≤ a then (1 : ℝ) else 0))
      = (d : ℝ) ^ R * ((Real.sqrt ((a : ℝ) + 2))⁻¹) ^ d
        + ∑ i : Fin d, ∑ c : Fin R → Fin d, (if cnt c i ≤ a then (1 : ℝ) else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_sched, Finset.sum_comm]
  have step3 : ∑ i : Fin d, ∑ c : Fin R → Fin d, (if cnt c i ≤ a then (1 : ℝ) else 0)
      ≤ (d : ℝ) * ((d : ℝ) ^ R * Real.exp (-(R : ℝ) / (4 * (d : ℝ)))) := by
    calc ∑ i : Fin d, ∑ c : Fin R → Fin d, (if cnt c i ≤ a then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin d, ((d : ℝ) ^ R * Real.exp (-(R : ℝ) / (4 * (d : ℝ)))) :=
          Finset.sum_le_sum fun i _ => sum_indicator_cnt_le hd R i
      _ = (d : ℝ) * ((d : ℝ) ^ R * Real.exp (-(R : ℝ) / (4 * (d : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [step1, step2.le, step3]

/-- The bulk term. -/
private lemma bulk_le (hd : 0 < d) {R : ℕ} (hR : 1 ≤ R) :
    ((Real.sqrt (((R / (4 * d) : ℕ) : ℝ) + 2))⁻¹) ^ d
      ≤ (Real.sqrt (4 * (d : ℝ))) ^ d * ((Real.sqrt (R : ℝ)) ^ d)⁻¹ := by
  have hmod : R < 4 * d * (R / (4 * d) + 1) := by
    have h2 : 0 < 4 * d := by omega
    calc R = 4 * d * (R / (4 * d)) + R % (4 * d) := (Nat.div_add_mod R (4 * d)).symm
      _ < 4 * d * (R / (4 * d)) + 4 * d := by have := Nat.mod_lt R h2; omega
      _ = 4 * d * (R / (4 * d) + 1) := by ring
  set a : ℕ := R / (4 * d) with ha
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hRle : (R : ℝ) / (4 * (d : ℝ)) ≤ (a : ℝ) + 2 := by
    have : (R : ℝ) ≤ 4 * (d : ℝ) * ((a : ℝ) + 2) := by
      have : (R : ℝ) < 4 * (d : ℝ) * ((a : ℝ) + 1) := by exact_mod_cast hmod
      nlinarith [hdR]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsq : Real.sqrt ((R : ℝ) / (4 * (d : ℝ))) ≤ Real.sqrt ((a : ℝ) + 2) :=
    Real.sqrt_le_sqrt hRle
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hsqpos : (0 : ℝ) < Real.sqrt ((R : ℝ) / (4 * (d : ℝ))) :=
    Real.sqrt_pos.mpr (by positivity)
  have hinv : (Real.sqrt ((a : ℝ) + 2))⁻¹
      ≤ Real.sqrt (4 * (d : ℝ)) / Real.sqrt (R : ℝ) := by
    have := inv_le_inv₀ (lt_of_lt_of_le hsqpos hsq) hsqpos |>.mpr hsq
    rw [Real.sqrt_div (le_of_lt hRpos)] at this
    rwa [inv_div] at this
  have hnn : (0 : ℝ) ≤ (Real.sqrt ((a : ℝ) + 2))⁻¹ := by positivity
  calc ((Real.sqrt ((a : ℝ) + 2))⁻¹) ^ d
      ≤ (Real.sqrt (4 * (d : ℝ)) / Real.sqrt (R : ℝ)) ^ d := pow_le_pow_left₀ hnn hinv d
    _ = (Real.sqrt (4 * (d : ℝ))) ^ d * ((Real.sqrt (R : ℝ)) ^ d)⁻¹ := by
        rw [div_pow, div_eq_mul_inv]

/-- The tail term. -/
private lemma tail_le (hd : 0 < d) {R : ℕ} (hR : 1 ≤ R) :
    (d : ℝ) * Real.exp (-(R : ℝ) / (4 * (d : ℝ)))
      ≤ (d : ℝ) * (Nat.factorial d : ℝ) * (4 * (d : ℝ)) ^ d * ((Real.sqrt (R : ℝ)) ^ d)⁻¹ := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  set s : ℝ := (R : ℝ) / (4 * (d : ℝ)) with hs
  have hspos : (0 : ℝ) < s := by rw [hs]; positivity
  have hterm : s ^ d / (Nat.factorial d : ℝ) ≤ Real.exp s := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (le_of_lt hspos) (d + 1))
    refine Finset.single_le_sum (f := fun i => s ^ i / (Nat.factorial i : ℝ)) ?_ ?_
    · intro i _
      positivity
    · simp
  have hpos : (0 : ℝ) < s ^ d / (Nat.factorial d : ℝ) := by positivity
  have hexp : Real.exp (-s) ≤ (Nat.factorial d : ℝ) / s ^ d := by
    rw [Real.exp_neg]
    have h := (inv_le_inv₀ (lt_of_lt_of_le hpos hterm) hpos).mpr hterm
    rwa [inv_div] at h
  have hsd : s ^ d = (R : ℝ) ^ d / (4 * (d : ℝ)) ^ d := by rw [hs, div_pow]
  have hfac : (Nat.factorial d : ℝ) / s ^ d
      = (Nat.factorial d : ℝ) * (4 * (d : ℝ)) ^ d / (R : ℝ) ^ d := by
    rw [hsd]
    field_simp
  have hsr : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
    have h1 : (R : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (R : ℝ) ≤ Real.sqrt ((R : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (R : ℝ) := Real.sqrt_sq (le_of_lt hRpos)
  have hge : (Real.sqrt (R : ℝ)) ^ d ≤ (R : ℝ) ^ d :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsr d
  have hinvle : ((R : ℝ) ^ d)⁻¹ ≤ ((Real.sqrt (R : ℝ)) ^ d)⁻¹ := by
    have h1 : (0 : ℝ) < (Real.sqrt (R : ℝ)) ^ d := by
      have : (0 : ℝ) < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr hRpos
      positivity
    exact inv_le_inv₀ (lt_of_lt_of_le h1 hge) h1 |>.mpr hge
  have hpos : (0 : ℝ) ≤ (d : ℝ) * (Nat.factorial d : ℝ) * (4 * (d : ℝ)) ^ d := by positivity
  rw [show -(R : ℝ) / (4 * (d : ℝ)) = -s from by rw [hs]; ring]
  calc (d : ℝ) * Real.exp (-s)
      ≤ (d : ℝ) * ((Nat.factorial d : ℝ) * (4 * (d : ℝ)) ^ d / (R : ℝ) ^ d) := by
        rw [← hfac]
        exact mul_le_mul_of_nonneg_left hexp (le_of_lt hdR)
    _ = ((d : ℝ) * (Nat.factorial d : ℝ) * (4 * (d : ℝ)) ^ d) * ((R : ℝ) ^ d)⁻¹ := by
        simp only [div_eq_mul_inv]; ring
    _ ≤ ((d : ℝ) * (Nat.factorial d : ℝ) * (4 * (d : ℝ)) ^ d) * ((Real.sqrt (R : ℝ)) ^ d)⁻¹ :=
        mul_le_mul_of_nonneg_left hinvle hpos

/-- `‖Q^R(0,·)‖_∞ ≤ C R^{-d/2}` -/
private theorem iterate_delta0_sup_bound (hd : 0 < d) {R : ℕ} (hR : 1 ≤ R) (x : Site d) :
    Q^[R] (delta0 : Site d → ℝ) x ≤ greenConst d * (R : ℝ) ^ (-(d : ℝ) / 2) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdRpow : (0 : ℝ) < (d : ℝ) ^ R := by positivity
  have h1 := iterate_delta0_le_sched hd R x
  have h2 := sched_sum_bound (d := d) hd R
  have h3 : Q^[R] (delta0 : Site d → ℝ) x
      ≤ ((Real.sqrt (((R / (4 * d) : ℕ) : ℝ) + 2))⁻¹) ^ d
        + (d : ℝ) * Real.exp (-(R : ℝ) / (4 * (d : ℝ))) := by
    refine le_trans h1 ?_
    rw [div_le_iff₀ hdRpow]
    calc ∑ c : Fin R → Fin d, ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)
        ≤ _ := h2
      _ = (((Real.sqrt (((R / (4 * d) : ℕ) : ℝ) + 2))⁻¹) ^ d
            + (d : ℝ) * Real.exp (-(R : ℝ) / (4 * (d : ℝ)))) * (d : ℝ) ^ R := by ring
  rw [rpow_neg_half_eq d R, greenConst, add_mul]
  linarith [h3, bulk_le (d := d) hd hR, tail_le (d := d) hd hR]

/-! ### The oscillation bound -/

/-- Upper bound on the Green kernel at the origin, the first of the three estimates giving the O(r^{-d/2}) decay of the walk's potential. -/
private lemma gR_le (hd : 0 < d) {R : ℕ} (hR : 1 ≤ R) (x : Site d) :
    gR R x ≤ 1 + ∑ r ∈ Finset.Ico 1 R, greenConst d * (r : ℝ) ^ (-(d : ℝ) / 2) := by
  have hsplit : Finset.range R = insert 0 (Finset.Ico 1 R) := by
    ext t
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot : (0 : ℕ) ∉ Finset.Ico 1 R := by simp
  have h0 : Q^[0] (delta0 : Site d → ℝ) x ≤ 1 := by
    rw [Function.iterate_zero_apply]
    unfold delta0
    split <;> norm_num
  have hrest : ∀ r ∈ Finset.Ico 1 R, Q^[r] (delta0 : Site d → ℝ) x
      ≤ greenConst d * (r : ℝ) ^ (-(d : ℝ) / 2) := by
    intro r hr
    exact iterate_delta0_sup_bound hd (Finset.mem_Ico.mp hr).1 x
  unfold gR
  rw [hsplit, Finset.sum_insert hnot]
  exact add_le_add h0 (Finset.sum_le_sum hrest)

/-- `osc(g_R) ≤ C log(R+1)` for `d = 2` and `≤ C` for `d ≥ 3` -/
private theorem gR_osc_bound (hd : 2 ≤ d) {R : ℕ} (hR : 1 ≤ R) (x y : Site d) :
    gR R x - gR R y
      ≤ (2 + 3 * greenConst d) * (if d = 2 then Real.log ((R : ℝ) + 1) else 1) := by
  have hd0 : 0 < d := by omega
  have hg : 0 ≤ greenConst d := greenConst_nonneg d
  have hxy : gR R x - gR R y ≤ gR R x := by
    have := gR_nonneg R y
    linarith
  have hmain := gR_le hd0 hR x
  by_cases hd2 : d = 2
  · subst hd2
    rw [if_pos rfl]
    have hterm : ∀ r ∈ Finset.Ico 1 R,
        greenConst 2 * ((r : ℝ) ^ (-((2 : ℕ) : ℝ) / 2)) = greenConst 2 * ((r : ℝ))⁻¹ := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      congr 1
      rw [show -((2 : ℕ) : ℝ) / 2 = -1 from by norm_num, Real.rpow_neg_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hmain
    have hharm := sum_inv_le_one_add_log R
    have hlogR : Real.log (R : ℝ) ≤ Real.log ((R : ℝ) + 1) := by
      refine Real.log_le_log ?_ (by linarith)
      exact_mod_cast hR
    have hlog2 : (1 : ℝ) ≤ 2 * Real.log ((R : ℝ) + 1) := by
      have h2 : (2 : ℝ) ≤ (R : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
        linarith
      have := Real.log_le_log (by norm_num) h2
      have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      linarith
    have hlognn : (0 : ℝ) ≤ Real.log ((R : ℝ) + 1) := by linarith
    nlinarith [hmain, hxy, hharm, hlogR, hlog2, hg, hlognn]
  · rw [if_neg hd2]
    have hd3 : 3 ≤ d := by omega
    have hterm : ∀ r ∈ Finset.Ico 1 R,
        greenConst d * ((r : ℝ) ^ (-(d : ℝ) / 2)) ≤ greenConst d * ((r : ℝ) ^ (-(3 : ℝ) / 2)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      refine mul_le_mul_of_nonneg_left ?_ hg
      refine Real.rpow_le_rpow_of_exponent_le hr1' ?_
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    have hsum : ∑ r ∈ Finset.Ico 1 R, greenConst d * ((r : ℝ) ^ (-(d : ℝ) / 2))
        ≤ greenConst d * 3 := by
      calc ∑ r ∈ Finset.Ico 1 R, greenConst d * ((r : ℝ) ^ (-(d : ℝ) / 2))
          ≤ ∑ r ∈ Finset.Ico 1 R, greenConst d * ((r : ℝ) ^ (-(3 : ℝ) / 2)) :=
            Finset.sum_le_sum hterm
        _ = greenConst d * ∑ r ∈ Finset.Ico 1 R, ((r : ℝ) ^ (-(3 : ℝ) / 2)) := by
            rw [Finset.mul_sum]
        _ ≤ greenConst d * 3 := mul_le_mul_of_nonneg_left (sum_rpow_three_halves_le R) hg
    linarith [hmain, hxy, hsum]

/-! ### The total variation bound -/

/-- Supplies the multinomial Chernoff estimate behind the sup bound, controlling the schedule average of the inverse square root counts by O(r^{-d/2}). -/
private lemma sum_inv_sqrt_cnt_le (hd : 0 < d) (r : ℕ) (i : Fin d) :
    ∑ c : Fin r → Fin d, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)
      ≤ (d : ℝ) ^ r * (Real.sqrt (d : ℝ) / Real.sqrt ((r : ℝ) + 1)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdpow : (0 : ℝ) < (d : ℝ) ^ r := by positivity
  set T : ℝ := ∑ c : Fin r → Fin d, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1) with hT
  have hTnn : 0 ≤ T := Finset.sum_nonneg fun c _ => one_div_sqrt_cnt_nonneg c i
  have hsq : ∀ c : Fin r → Fin d,
      ((1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)) ^ 2 = (1 : ℝ) / ((cnt c i : ℝ) + 1) := by
    intro c
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r → Fin d))
    (fun _ => (1 : ℝ)) (fun c => (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hCS
  rw [Finset.sum_congr rfl fun c _ => hsq c] at hCS
  have hcard : ((Fintype.card (Fin r → Fin d) : ℕ) : ℝ) = (d : ℝ) ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [hcard] at hCS
  have hV := sum_inv_cnt_succ_le (d := d) r i
  have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hT2 : T ^ 2 ≤ ((d : ℝ) ^ r * (Real.sqrt (d : ℝ) / Real.sqrt ((r : ℝ) + 1))) ^ 2 := by
    have hstep : T ^ 2 ≤ (d : ℝ) ^ r * ((d : ℝ) ^ (r + 1) / ((r : ℝ) + 1)) := by
      refine le_trans hCS ?_
      exact mul_le_mul_of_nonneg_left hV (le_of_lt hdpow)
    have hrhs : ((d : ℝ) ^ r * (Real.sqrt (d : ℝ) / Real.sqrt ((r : ℝ) + 1))) ^ 2
        = (d : ℝ) ^ r * ((d : ℝ) ^ (r + 1) / ((r : ℝ) + 1)) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hdR), Real.sq_sqrt (le_of_lt hrpos),
        ← pow_mul]
      rw [pow_succ]
      field_simp
      ring
    rw [hrhs]
    exact hstep
  have hrhsnn : (0 : ℝ) ≤ (d : ℝ) ^ r * (Real.sqrt (d : ℝ) / Real.sqrt ((r : ℝ) + 1)) := by
    positivity
  nlinarith [hT2, hTnn, hrhsnn]

/-- Bounds the total variation distance, over the box of sites, between the r-step walk distribution started at the origin and the same distribution started one step in the i-direction. -/
private lemma sum_box_abs_diff_iterate_le (hd : 0 < d) {r L : ℕ} (hrL : r + 1 ≤ L) (i : Fin d) :
    ∑ x ∈ originBox d L, |Q^[r] (delta0 : Site d → ℝ) (x + dirVec ((i, true) : Dir d))
        - Q^[r] (delta0 : Site d → ℝ) x|
      ≤ 2 * (Real.sqrt (d : ℝ) / Real.sqrt ((r : ℝ) + 1)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdpow : (0 : ℝ) < (d : ℝ) ^ r := by positivity
  refine le_trans (sum_box_abs_diff_iterate hd hrL i) ?_
  rw [div_le_iff₀ hdpow]
  calc ∑ c : Fin r → Fin d, 2 * P1 (cnt c i) 0
      ≤ ∑ c : Fin r → Fin d, 2 * ((1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)) :=
        Finset.sum_le_sum fun c _ => by
          have := P1_zero_le_inv_sqrt (cnt c i)
          linarith
    _ = 2 * ∑ c : Fin r → Fin d, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * ((d : ℝ) ^ r * (Real.sqrt (d : ℝ) / Real.sqrt ((r : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_cnt_le hd r i) (by norm_num)
    _ = 2 * (Real.sqrt (d : ℝ) / Real.sqrt ((r : ℝ) + 1)) * (d : ℝ) ^ r := by ring

/-- The potential of the Green kernel is constant (with zero gradient) at sites outside the box of radius R, which is the boundary condition used in the charge and resistance estimates. -/
private lemma gR_grad_eq_zero_of_notMem {R : ℕ} {p : Site d × Fin d}
    (hp : p ∉ originBox d (R + 1) ×ˢ (Finset.univ : Finset (Fin d))) :
    |gR R (p.1 + dirVec (p.2, true)) - gR R p.1| = 0 := by
  have hp1 : p.1 ∉ originBox d (R + 1) := fun h =>
    hp (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
  obtain ⟨j, hj⟩ := exists_of_notMem_box hp1
  have h1 : gR R p.1 = 0 := by
    refine gR_eq_zero_of_lt (i := j) ?_
    push_cast at hj ⊢
    omega
  have h2 : gR R (p.1 + dirVec (p.2, true)) = 0 := by
    refine gR_eq_zero_of_lt (i := j) ?_
    have hb : |dirVec ((p.2, true) : Dir d) j| ≤ 1 := abs_dirVec_le_one _ j
    have hcoord : (p.1 + dirVec ((p.2, true) : Dir d)) j
        = p.1 j + dirVec ((p.2, true) : Dir d) j := rfl
    have habs : |p.1 j| ≤ |p.1 j + dirVec ((p.2, true) : Dir d) j|
        + |dirVec ((p.2, true) : Dir d) j| := by
      simpa using abs_add_le (p.1 j + dirVec ((p.2, true) : Dir d) j)
        (-(dirVec ((p.2, true) : Dir d) j))
    rw [hcoord]
    push_cast at hj ⊢
    omega
  rw [h1, h2]
  norm_num

/-- `∑_{{x,y}} |g_R(y) - g_R(x)| ≤ 4 d^{3/2} √R` -/
private theorem gR_tv_bound (hd : 0 < d) (R : ℕ) :
    (∑' p : Site d × Fin d, |gR R (p.1 + dirVec (p.2, true)) - gR R p.1|)
      ≤ 4 * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (R : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [tsum_eq_sum (s := originBox d (R + 1) ×ˢ (Finset.univ : Finset (Fin d)))
    fun _ hp => gR_grad_eq_zero_of_notMem hp, Finset.sum_product]
  have hstep : ∀ x ∈ originBox d (R + 1), ∀ i : Fin d,
      |gR R (x + dirVec ((i, true) : Dir d)) - gR R x|
        ≤ ∑ r ∈ Finset.range R, |Q^[r] (delta0 : Site d → ℝ) (x + dirVec ((i, true) : Dir d))
            - Q^[r] (delta0 : Site d → ℝ) x| := by
    intro x _ i
    unfold gR
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ∑ x ∈ originBox d (R + 1), ∑ i : Fin d, |gR R (x + dirVec ((i, true) : Dir d)) - gR R x|
      ≤ ∑ x ∈ originBox d (R + 1), ∑ i : Fin d, ∑ r ∈ Finset.range R,
          |Q^[r] (delta0 : Site d → ℝ) (x + dirVec ((i, true) : Dir d))
            - Q^[r] (delta0 : Site d → ℝ) x| :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i _ => hstep x hx i
    _ = ∑ i : Fin d, ∑ r ∈ Finset.range R, ∑ x ∈ originBox d (R + 1),
          |Q^[r] (delta0 : Site d → ℝ) (x + dirVec ((i, true) : Dir d))
            - Q^[r] (delta0 : Site d → ℝ) x| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ∑ _i : Fin d, ∑ r ∈ Finset.range R,
          2 * (Real.sqrt (d : ℝ) / Real.sqrt ((r : ℝ) + 1)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r hr =>
          sum_box_abs_diff_iterate_le hd (by
            have := Finset.mem_range.mp hr
            omega) i
    _ = (d : ℝ) * (2 * Real.sqrt (d : ℝ)
          * ∑ r ∈ Finset.range R, (1 : ℝ) / Real.sqrt ((r : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ ≤ (d : ℝ) * (2 * Real.sqrt (d : ℝ) * (2 * Real.sqrt (R : ℝ))) := by
        have h1 : (0 : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_inv_sqrt_le R) h1) (le_of_lt hdR)
    _ = 4 * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (R : ℝ) := by
        rw [rpow_three_halves]
        ring

end TongWorld.LatticeWalk

/- Original module: LatticeProb/Walk/SimpleRandomWalkKernels/SRWSup.lean -/
/-
The on-diagonal sup bound for the simple random walk kernel on `ℤ^d`.

The schedule decomposition of `TongWorld.LatticeWalk/Walk/SimpleRandomWalkKernels/SRWDecomp.lean` writes the
`r`-step simple kernel as the average over coordinate schedules of a product of
one-dimensional kernels, and `TongWorld.LatticeWalk/Walk/SimpleRandomWalkKernels/SRWOneDim.lean` bounds each such
factor by `√2 / √(n+1)`.  Feeding those two facts into the multinomial Chernoff
estimate already used for the lazy walk in `TongWorld.LatticeWalk/Walk/SimpleRandomWalkKernels/GreenBounds.lean`
gives `srwHeat d R x ≤ √2^d · C_d · R^{-d/2}`, the simple-walk counterpart of
`TongWorld.LatticeWalk.iterate_delta0_sup_bound`.  The only difference from the lazy
statement is the constant `√2^d`, one factor of `√2` per coordinate coming from
the parity of the one-dimensional walk.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TongWorld.LatticeWalk

open Finset

variable {d : ℕ}

/-- The product kernel of a schedule is bounded by the corresponding product of
one-dimensional peaks, at the cost of one factor `√2` per coordinate. -/
private lemma KS_le_prod (n : Fin d → ℕ) (x : Site d) :
    KS n x ≤ Real.sqrt 2 ^ d * ∏ i, (1 : ℝ) / Real.sqrt ((n i : ℝ) + 1) := by
  have hterm : KS n x ≤ ∏ i : Fin d, Real.sqrt 2 / Real.sqrt ((n i : ℝ) + 1) := by
    unfold KS
    exact Finset.prod_le_prod (fun i _ => S1_nonneg (n i) (x i))
      (fun i _ => srwHeat_one_le (n i) (x i))
  refine le_trans hterm (le_of_eq ?_)
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.prod_const_one, Finset.card_univ, Fintype.card_fin]
  ring

/-- The schedule bound for the simple walk: the `r`-step kernel is at most
`√2^d` times the schedule average of `∏_i (N_i+1)^{-1/2}`. -/
private lemma srwHeat_le_sched (hd : 0 < d) (r : ℕ) (x : Site d) :
    srwHeat d r x
      ≤ Real.sqrt 2 ^ d
        * (∑ c : Fin r → Fin d, ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)) / (d : ℝ) ^ r := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdpow : (0 : ℝ) < (d : ℝ) ^ r := by positivity
  rw [srwHeat_eq_sched hd r x, div_le_div_iff_of_pos_right hdpow, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => KS_le_prod (cnt c) x

/-- `‖P^R(0, ·)‖_∞ ≤ √2^d · C_d · R^{-d/2}` for the simple random walk. -/
theorem srwHeat_sup_bound (hd : 0 < d) {R : ℕ} (hR : 1 ≤ R) (x : Site d) :
    srwHeat d R x ≤ Real.sqrt 2 ^ d * greenConst d * (R : ℝ) ^ (-(d : ℝ) / 2) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdRpow : (0 : ℝ) < (d : ℝ) ^ R := by positivity
  have hs2 : (0 : ℝ) ≤ Real.sqrt 2 ^ d := by positivity
  have hSAB : (∑ c : Fin R → Fin d, ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)) / (d : ℝ) ^ R
      ≤ ((Real.sqrt (((R / (4 * d) : ℕ) : ℝ) + 2))⁻¹) ^ d
        + (d : ℝ) * Real.exp (-(R : ℝ) / (4 * (d : ℝ))) := by
    rw [div_le_iff₀ hdRpow]
    calc ∑ c : Fin R → Fin d, ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1)
        ≤ _ := sched_sum_bound (d := d) hd R
      _ = (((Real.sqrt (((R / (4 * d) : ℕ) : ℝ) + 2))⁻¹) ^ d
            + (d : ℝ) * Real.exp (-(R : ℝ) / (4 * (d : ℝ)))) * (d : ℝ) ^ R := by ring
  have hAB : ((Real.sqrt (((R / (4 * d) : ℕ) : ℝ) + 2))⁻¹) ^ d
      + (d : ℝ) * Real.exp (-(R : ℝ) / (4 * (d : ℝ)))
      ≤ greenConst d * ((Real.sqrt (R : ℝ)) ^ d)⁻¹ := by
    rw [greenConst, add_mul]
    linarith [bulk_le (d := d) hd hR, tail_le (d := d) hd hR]
  calc srwHeat d R x
      ≤ Real.sqrt 2 ^ d
        * (∑ c : Fin R → Fin d, ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1))
          / (d : ℝ) ^ R := srwHeat_le_sched hd R x
    _ = Real.sqrt 2 ^ d
        * ((∑ c : Fin R → Fin d, ∏ i, (1 : ℝ) / Real.sqrt ((cnt c i : ℝ) + 1))
          / (d : ℝ) ^ R) := mul_div_assoc _ _ _
    _ ≤ Real.sqrt 2 ^ d * (((Real.sqrt (((R / (4 * d) : ℕ) : ℝ) + 2))⁻¹) ^ d
          + (d : ℝ) * Real.exp (-(R : ℝ) / (4 * (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left hSAB hs2
    _ ≤ Real.sqrt 2 ^ d * (greenConst d * ((Real.sqrt (R : ℝ)) ^ d)⁻¹) :=
        mul_le_mul_of_nonneg_left hAB hs2
    _ = Real.sqrt 2 ^ d * greenConst d * (R : ℝ) ^ (-(d : ℝ) / 2) := by
        rw [rpow_neg_half_eq d R]; ring

end TongWorld.LatticeWalk
