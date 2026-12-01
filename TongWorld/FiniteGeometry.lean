import TongWorld.Causal

/-! # Exact finite null-coordinate counting

The integer dependency lattice is carried to integer null-coordinate pairs
with equal parity. Its finite causal diamonds therefore require parity-aware
counting, rather than replacing the count by a continuum area. -/

namespace TongWorld

private theorem mem_finset_product {α β : Type*} (p : α × β)
    (s : Finset α) (t : Finset β) :
    p ∈ s.product t ↔ p.1 ∈ s ∧ p.2 ∈ t := by
  rcases p with ⟨a, b⟩
  exact Finset.mem_product

/-- Inclusive null-coordinate rectangle restricted to the original lattice. -/
def nullLatticeRectangle (a b : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (a + 1)).product (Finset.range (b + 1))).filter
    (fun p => p.1 % 2 = p.2 % 2)

private def evenPair : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun p := (2 * p.1, 2 * p.2)
  inj' := by
    intro p q h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext <;> dsimp at * <;> omega

private def oddPair : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun p := (2 * p.1 + 1, 2 * p.2 + 1)
  inj' := by
    intro p q h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext <;> dsimp at * <;> omega

private theorem null_rectangle_split (a b : ℕ) :
    nullLatticeRectangle a b =
      ((Finset.range (a / 2 + 1)).product
        (Finset.range (b / 2 + 1))).map evenPair ∪
      ((Finset.range ((a + 1) / 2)).product
        (Finset.range ((b + 1) / 2))).map oddPair := by
  ext p
  simp only [nullLatticeRectangle, Finset.mem_filter, mem_finset_product,
    Finset.mem_range, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro ⟨⟨hpa, hpb⟩, hpar⟩
    by_cases he : p.1 % 2 = 0
    · left
      refine ⟨(p.1 / 2, p.2 / 2), ⟨by omega, by omega⟩, ?_⟩
      apply Prod.ext <;> dsimp [evenPair] <;> omega
    · right
      refine ⟨(p.1 / 2, p.2 / 2), ⟨by omega, by omega⟩, ?_⟩
      apply Prod.ext <;> dsimp [oddPair] <;> omega
  · rintro (⟨q, ⟨hqa, hqb⟩, hq⟩ | ⟨q, ⟨hqa, hqb⟩, hq⟩)
    · subst p
      dsimp [evenPair]
      omega
    · subst p
      dsimp [oddPair]
      omega

/-- Exact finite count. The two summands count the even-even and odd-odd
null-coordinate pairs, including the boundary and the zero-size rectangle. -/
theorem null_lattice_rectangle_card (a b : ℕ) :
    (nullLatticeRectangle a b).card =
      (a / 2 + 1) * (b / 2 + 1) + ((a + 1) / 2) * ((b + 1) / 2) := by
  rw [null_rectangle_split]
  have hd : Disjoint
      (((Finset.range (a / 2 + 1)).product
        (Finset.range (b / 2 + 1))).map evenPair)
      (((Finset.range ((a + 1) / 2)).product
        (Finset.range ((b + 1) / 2))).map oddPair) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x, hx, hxp⟩ := Finset.mem_map.mp hp
    obtain ⟨y, hy, hyp⟩ := Finset.mem_map.mp hq
    have he := congrArg Prod.fst (hxp.trans hyp.symm)
    dsimp [evenPair, oddPair] at he
    omega
  rw [Finset.card_union_of_disjoint hd]
  simp

private theorem parity_card_arithmetic (a b : ℕ) :
    (a / 2 + 1) * (b / 2 + 1) + ((a + 1) / 2) * ((b + 1) / 2) =
      ((a + 1) * (b + 1) + 1) / 2 := by
  have ha : a = 2 * (a / 2) + a % 2 := by omega
  have hb : b = 2 * (b / 2) + b % 2 := by omega
  have ha' : (a + 1) / 2 = a / 2 + a % 2 := by omega
  have hb' : (b + 1) / 2 = b / 2 + b % 2 := by omega
  have har : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hbr : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases har with har | har <;> rcases hbr with hbr | hbr
  all_goals
    have he : (a + 1) * (b + 1) + 1 =
        (2 * (a / 2) + a % 2 + 1) * (2 * (b / 2) + b % 2 + 1) + 1 := by
      rw [← ha, ← hb]
    have hlo : 2 * ((a / 2 + 1) * (b / 2 + 1) +
        ((a + 1) / 2) * ((b + 1) / 2)) ≤ (a + 1) * (b + 1) + 1 := by
      rw [ha', hb', har, hbr]
      simp only [har, hbr] at he
      nlinarith [he]
    have hhi : (a + 1) * (b + 1) + 1 <
        2 * (((a / 2 + 1) * (b / 2 + 1) +
          ((a + 1) / 2) * ((b + 1) / 2)) + 1) := by
      rw [ha', hb', har, hbr]
      simp only [har, hbr] at he
      nlinarith [he]
    omega

/-- A compact exact formula: half the inclusive rectangle size, rounded up.
This holds for every pair of side lengths, without an endpoint parity premise. -/
theorem null_lattice_rectangle_card_closed (a b : ℕ) :
    (nullLatticeRectangle a b).card = ((a + 1) * (b + 1) + 1) / 2 := by
  rw [null_lattice_rectangle_card, parity_card_arithmetic]

/-- Closed causal interval from `(0,0)` to `(N,J)` in the static dependency
lattice. The finite ambient box is redundant once the four cone inequalities hold. -/
def latticeCausalDiamond (N : ℕ) (J : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (0 : ℤ) N).product (Finset.Icc (-(N : ℤ)) N)).filter
    (fun p => -p.1 ≤ p.2 ∧ p.2 ≤ p.1 ∧
      -((N : ℤ) - p.1) ≤ J - p.2 ∧ J - p.2 ≤ (N : ℤ) - p.1)

/-- The null-coordinate transformation is a bijection on the exact finite
diamond. Equal parity is essential to its inverse landing on integer nodes. -/
theorem lattice_diamond_card_null (N : ℕ) (J : ℤ)
    (hl : -(N : ℤ) ≤ J) (hr : J ≤ (N : ℤ)) :
    (latticeCausalDiamond N J).card =
      (nullLatticeRectangle ((N : ℤ) + J).toNat ((N : ℤ) - J).toNat).card := by
  apply Finset.card_bij
    (fun p _ => ((p.1 + p.2).toNat, (p.1 - p.2).toNat))
  · intro p hp
    simp only [latticeCausalDiamond, Finset.mem_filter, mem_finset_product,
      Finset.mem_Icc] at hp
    simp only [nullLatticeRectangle, Finset.mem_filter, mem_finset_product,
      Finset.mem_range]
    omega
  · intro p hp q hq he
    simp only [latticeCausalDiamond, Finset.mem_filter, mem_finset_product,
      Finset.mem_Icc] at hp hq
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    apply Prod.ext <;> dsimp at * <;> omega
  · intro q hq
    simp only [nullLatticeRectangle, Finset.mem_filter, mem_finset_product,
      Finset.mem_range] at hq
    let n : ℤ := ((q.1 + q.2) / 2 : ℕ)
    let j : ℤ := (q.1 : ℤ) - n
    refine ⟨(n, j), ?_, ?_⟩
    · simp only [latticeCausalDiamond, Finset.mem_filter, mem_finset_product,
        Finset.mem_Icc]
      dsimp [n, j]
      omega
    · apply Prod.ext <;> dsimp [n, j] <;> omega

/-- Exact discrete counterpart of the continuum diamond-area formula.
Integer division is the floor; the additional `N+1` counts the finite boundary
correction, including null-separated and coincident endpoints. -/
theorem lattice_causal_diamond_card (N : ℕ) (J : ℤ)
    (hl : -(N : ℤ) ≤ J) (hr : J ≤ (N : ℤ)) :
    ((latticeCausalDiamond N J).card : ℤ) =
      ((N : ℤ) ^ 2 - J ^ 2) / 2 + N + 1 := by
  rw [lattice_diamond_card_null N J hl hr, null_lattice_rectangle_card_closed]
  have ha : 0 ≤ (N : ℤ) + J := by omega
  have hb : 0 ≤ (N : ℤ) - J := by omega
  have he : ((N : ℤ) + J + 1) * ((N : ℤ) - J + 1) + 1 =
      (N : ℤ) ^ 2 - J ^ 2 + 2 * (N + 1) := by ring
  push_cast
  rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb, he]
  omega

/-- The exact boundary correction lies between `N+1/2` and `N+1` in real
units. In particular the leading area is a lower bound even at null endpoints. -/
theorem lattice_diamond_area_error (N : ℕ) (J : ℤ)
    (hl : -(N : ℤ) ≤ J) (hr : J ≤ (N : ℤ)) :
    (N : ℝ) + 1 / 2 ≤
        (latticeCausalDiamond N J).card - ((N : ℝ) ^ 2 - (J : ℝ) ^ 2) / 2 ∧
      (latticeCausalDiamond N J).card - ((N : ℝ) ^ 2 - (J : ℝ) ^ 2) / 2 ≤
        (N : ℝ) + 1 := by
  have hc := lattice_causal_diamond_card N J hl hr
  have hrem : 0 ≤ ((N : ℤ) ^ 2 - J ^ 2) % 2 ∧
      ((N : ℤ) ^ 2 - J ^ 2) % 2 ≤ 1 := by omega
  have hlow : (N : ℤ) ^ 2 - J ^ 2 + 2 * N + 1 ≤
      2 * (latticeCausalDiamond N J).card := by omega
  have hupp : 2 * (latticeCausalDiamond N J).card ≤
      (N : ℤ) ^ 2 - J ^ 2 + 2 * N + 2 := by omega
  have hlow' : (N : ℝ) ^ 2 - (J : ℝ) ^ 2 + 2 * N + 1 ≤
      2 * (latticeCausalDiamond N J).card := by exact_mod_cast hlow
  have hupp' : 2 * (latticeCausalDiamond N J).card ≤
      (N : ℝ) ^ 2 - (J : ℝ) ^ 2 + 2 * N + 2 := by exact_mod_cast hupp
  constructor <;> linarith

/-- The continuum area approximates counts uniformly inside each fixed
strictly timelike cone. The explicit bound is of order `1/N`. -/
theorem lattice_diamond_relative_error (N : ℕ) (J : ℤ) (ρ : ℝ)
    (hN : 0 < N) (hρ : 0 ≤ ρ) (hρone : ρ < 1)
    (hJ : |(J : ℝ)| ≤ ρ * N) :
    let area : ℝ := ((N : ℝ) ^ 2 - (J : ℝ) ^ 2) / 2
    0 ≤ ((latticeCausalDiamond N J).card - area) / area ∧
      ((latticeCausalDiamond N J).card - area) / area ≤
        2 * (N + 1) / ((1 - ρ ^ 2) * N ^ 2) := by
  dsimp only
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hbound : |(J : ℝ)| ≤ (N : ℝ) := by
    have hs := mul_le_mul_of_nonneg_right hρone.le hN'.le
    linarith [hJ]
  have hl : -(N : ℤ) ≤ J := by exact_mod_cast (abs_le.mp hbound).1
  have hr : J ≤ (N : ℤ) := by exact_mod_cast (abs_le.mp hbound).2
  have hunit : 0 < 1 - ρ ^ 2 := by
    have hp := mul_pos (sub_pos.mpr hρone) (show 0 < 1 + ρ by linarith)
    nlinarith
  have hden : 0 < (1 - ρ ^ 2) * (N : ℝ) ^ 2 :=
    mul_pos hunit (sq_pos_of_pos hN')
  have habs := abs_le.mp hJ
  have hprod : 0 ≤ (ρ * N - (J : ℝ)) * (ρ * N + (J : ℝ)) :=
    mul_nonneg (by linarith [habs.2]) (by linarith [habs.1])
  have harea : (1 - ρ ^ 2) * (N : ℝ) ^ 2 ≤
      (N : ℝ) ^ 2 - (J : ℝ) ^ 2 := by nlinarith [hprod]
  have hpos : 0 < ((N : ℝ) ^ 2 - (J : ℝ) ^ 2) / 2 := by linarith
  obtain ⟨hlo, hup⟩ := lattice_diamond_area_error N J hl hr
  constructor
  · apply div_nonneg _ hpos.le
    linarith
  · apply (div_le_div_iff₀ hpos hden).2
    have h₁ := mul_le_mul_of_nonneg_right hup hden.le
    have h₂ := mul_le_mul_of_nonneg_left harea (show 0 ≤ (N : ℝ) + 1 by positivity)
    nlinarith

/-- Reverse triangle inequality for future-directed proper intervals in any
normed spatial geometry; Euclidean space gives every Minkowski dimension.
Degenerate null vectors are included without an invertibility premise. -/
theorem normed_proper_interval_superadditive {E : Type*}
    [NormedAddCommGroup E] (t s : ℝ) (x y : E)
    (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ s) :
    Real.sqrt (t ^ 2 - ‖x‖ ^ 2) + Real.sqrt (s ^ 2 - ‖y‖ ^ 2) ≤
      Real.sqrt ((t + s) ^ 2 - ‖x + y‖ ^ 2) := by
  have h := proper_interval_superadditive (t + ‖x‖) (t - ‖x‖)
    (s + ‖y‖) (s - ‖y‖)
    (by linarith [norm_nonneg x]) (by linarith)
    (by linarith [norm_nonneg y]) (by linarith)
  have h₁ : (t + ‖x‖) * (t - ‖x‖) = t ^ 2 - ‖x‖ ^ 2 := by ring
  have h₂ : (s + ‖y‖) * (s - ‖y‖) = s ^ 2 - ‖y‖ ^ 2 := by ring
  have h₃ : ((t + ‖x‖) + (s + ‖y‖)) * ((t - ‖x‖) + (s - ‖y‖)) =
      (t + s) ^ 2 - (‖x‖ + ‖y‖) ^ 2 := by ring
  rw [h₁, h₂, h₃] at h
  apply h.trans
  apply Real.sqrt_le_sqrt
  have hn := norm_add_le x y
  have hsquare : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 hn
  linarith

/-- The straight future-directed displacement maximizes proper duration
among every finite collection of causal segments with the same total.
This is the finite polygonal version of the flat-spacetime clock principle. -/
theorem finite_proper_interval_maximal {ι E : Type*}
    [NormedAddCommGroup E] (S : Finset ι) (t : ι → ℝ) (x : ι → E)
    (h : ∀ i ∈ S, ‖x i‖ ≤ t i) :
    ∑ i ∈ S, Real.sqrt ((t i) ^ 2 - ‖x i‖ ^ 2) ≤
      Real.sqrt ((∑ i ∈ S, t i) ^ 2 - ‖∑ i ∈ S, x i‖ ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha' := h a (Finset.mem_insert_self a S)
    have hS : ∀ i ∈ S, ‖x i‖ ≤ t i :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hsum : ‖∑ i ∈ S, x i‖ ≤ ∑ i ∈ S, t i := by
      calc
        _ ≤ ∑ i ∈ S, ‖x i‖ := norm_sum_le _ _
        _ ≤ _ := Finset.sum_le_sum hS
    simp only [Finset.sum_insert ha]
    exact (add_le_add_left (ih hS) _).trans
      (normed_proper_interval_superadditive (t a) (∑ i ∈ S, t i)
        (x a) (∑ i ∈ S, x i) ha' hsum)

end TongWorld
