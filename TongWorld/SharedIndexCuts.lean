import TongWorld.ArithmeticBlocks
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # From shared indices to a cut matrix

For index j, each vertex in its support S j carries a copy of a label in
Fin (d j). A tensor entry is the product, over shared indices, of the
indicators that all copies agree. A cut C assigns the copies to rows and
columns. We construct the two embeddings of consistent assignments and
derive the cut rank and its stability under simultaneous errors.
-/

namespace TongWorld.ArithmeticCuts

open Matrix
open scoped Classical BigOperators
noncomputable section

variable {V J : Type*}
variable (S : J → Finset V) (d : J → ℕ) (C : Finset V)

/-- The index has at least one copy on the row side. -/
def meetsLeft (S : J → Finset V) (C : Finset V) (j : J) : Prop :=
  ∃ v, v ∈ S j ∧ v ∈ C

/-- The index has at least one copy on the column side. -/
def meetsRight (S : J → Finset V) (C : Finset V) (j : J) : Prop :=
  ∃ v, v ∈ S j ∧ v ∉ C

/-- Row labels before imposing agreement of repeated copies. -/
abbrev SharedRows (S : J → Finset V) (d : J → ℕ) (C : Finset V) :=
  ∀ j, {v : V // v ∈ S j ∧ v ∈ C} → Fin (d j)

/-- Column labels before imposing agreement of repeated copies. -/
abbrev SharedCols (S : J → Finset V) (d : J → ℕ) (C : Finset V) :=
  ∀ j, {v : V // v ∈ S j ∧ v ∉ C} → Fin (d j)

abbrev LeftLabels (S : J → Finset V) (d : J → ℕ) (C : Finset V) :=
  ∀ j : {j // meetsLeft S C j ∧ ¬meetsRight S C j}, Fin (d j.val)

abbrev RightLabels (S : J → Finset V) (d : J → ℕ) (C : Finset V) :=
  ∀ j : {j // ¬meetsLeft S C j ∧ meetsRight S C j}, Fin (d j.val)

abbrev CrossingLabels (S : J → Finset V) (d : J → ℕ) (C : Finset V) :=
  ∀ j : {j // meetsLeft S C j ∧ meetsRight S C j}, Fin (d j.val)

/-- Replicate one label per index across its copies on the left. -/
def sharedRowCode (a : LeftLabels S d C) (i : CrossingLabels S d C) : SharedRows S d C :=
  fun j v => if h : meetsRight S C j then i ⟨j, ⟨v.val, v.property⟩, h⟩
    else a ⟨j, ⟨v.val, v.property⟩, h⟩

/-- Replicate one label per index across its copies on the right. -/
def sharedColCode (b : RightLabels S d C) (i : CrossingLabels S d C) : SharedCols S d C :=
  fun j v => if h : meetsLeft S C j then i ⟨j, h, v.val, v.property⟩
    else b ⟨j, h, v.val, v.property⟩

def sharedRowEmbedding : LeftLabels S d C × CrossingLabels S d C ↪ SharedRows S d C where
  toFun p := sharedRowCode S d C p.1 p.2
  inj' := by
    rintro ⟨a,i⟩ ⟨a',i'⟩ h
    change sharedRowCode S d C a i = sharedRowCode S d C a' i' at h
    apply Prod.ext
    · funext j
      obtain ⟨v,hv⟩ := j.property.1
      have he := congrFun (congrFun h j.val) ⟨v,hv⟩
      simpa only [sharedRowCode, dif_neg j.property.2] using he
    · funext j
      obtain ⟨v,hv⟩ := j.property.1
      have he := congrFun (congrFun h j.val) ⟨v,hv⟩
      simpa only [sharedRowCode, dif_pos j.property.2] using he

def sharedColEmbedding : RightLabels S d C × CrossingLabels S d C ↪ SharedCols S d C where
  toFun p := sharedColCode S d C p.1 p.2
  inj' := by
    rintro ⟨b,i⟩ ⟨b',i'⟩ h
    change sharedColCode S d C b i = sharedColCode S d C b' i' at h
    apply Prod.ext
    · funext j
      obtain ⟨v,hv⟩ := j.property.2
      have he := congrFun (congrFun h j.val) ⟨v,hv⟩
      simpa only [sharedColCode, dif_neg j.property.1] using he
    · funext j
      obtain ⟨v,hv⟩ := j.property.2
      have he := congrFun (congrFun h j.val) ⟨v,hv⟩
      simpa only [sharedColCode, dif_pos j.property.1] using he

variable [Fintype J]

/-- The cut of the product tensor. Independent assignments include every
inconsistent choice of local copies, so zero rows and columns are retained. -/
def sharedIndexCut : Matrix (SharedRows S d C) (SharedCols S d C) ℝ :=
  Matrix.of fun x y => ∏ j, if ∃ z : Fin (d j), (∀ v, x j v = z) ∧ (∀ v, y j v = z)
    then (1 : ℝ) else 0

private theorem labels_of_nonzero {x : SharedRows S d C} {y : SharedCols S d C}
    (hne : sharedIndexCut S d C x y ≠ 0) :
    ∃ z : ∀ j, Fin (d j), (∀ j v, x j v = z j) ∧ (∀ j v, y j v = z j) := by
  have hall (j : J) : ∃ z : Fin (d j), (∀ v, x j v = z) ∧ (∀ v, y j v = z) := by
    by_contra h
    rw [sharedIndexCut, Matrix.of_apply] at hne
    exact (Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ _)) (if_neg h)
  choose z hz using hall
  exact ⟨z, fun j => (hz j).1, fun j => (hz j).2⟩

/-- Outside the two embedding ranges at least one index has disagreeing copies. -/
theorem shared_index_padding_zero (x : SharedRows S d C) (y : SharedCols S d C)
    (h : x ∉ Set.range (sharedRowEmbedding S d C) ∨ y ∉ Set.range (sharedColEmbedding S d C)) :
    sharedIndexCut S d C x y = 0 := by
  by_contra hne
  obtain ⟨z,hx,hy⟩ := labels_of_nonzero S d C hne
  let i : CrossingLabels S d C := fun j => z j.val
  rcases h with h | h
  · let a : LeftLabels S d C := fun j => z j.val
    apply h
    refine ⟨(a,i), ?_⟩
    change sharedRowCode S d C a i = x
    funext j v
    rw [hx, sharedRowCode]
    split_ifs <;> rfl
  · let b : RightLabels S d C := fun j => z j.val
    apply h
    refine ⟨(b,i), ?_⟩
    change sharedColCode S d C b i = y
    funext j v
    rw [hy, sharedColCode]
    split_ifs <;> rfl

/-- Every choice of internal assignments produces the same identity block. -/
theorem shared_index_identity_block (hd : ∀ j, 0 < d j)
    (a : LeftLabels S d C) (b : RightLabels S d C) (i k : CrossingLabels S d C) :
    sharedIndexCut S d C (sharedRowEmbedding S d C (a,i)) (sharedColEmbedding S d C (b,k)) =
      (1 : Matrix (CrossingLabels S d C) (CrossingLabels S d C) ℝ) i k := by
  change sharedIndexCut S d C (sharedRowCode S d C a i) (sharedColCode S d C b k) = _
  rw [Matrix.one_apply]
  split_ifs with he
  · subst k
    rw [sharedIndexCut, Matrix.of_apply]
    refine Finset.prod_eq_one fun j _ => if_pos ?_
    by_cases hl : meetsLeft S C j
    · by_cases hr : meetsRight S C j
      · exact ⟨i ⟨j,hl,hr⟩, fun _ => dif_pos hr, fun _ => dif_pos hl⟩
      · exact ⟨a ⟨j,hl,hr⟩, fun _ => dif_neg hr, fun v => (hr ⟨v.val,v.property⟩).elim⟩
    · by_cases hr : meetsRight S C j
      · exact ⟨b ⟨j,hl,hr⟩, fun v => (hl ⟨v.val,v.property⟩).elim, fun _ => dif_neg hl⟩
      · exact ⟨⟨0,hd j⟩, fun v => (hl ⟨v.val,v.property⟩).elim,
          fun v => (hr ⟨v.val,v.property⟩).elim⟩
  · by_contra hne
    obtain ⟨z,hx,hy⟩ := labels_of_nonzero S d C hne
    apply he
    funext j
    obtain ⟨v,hv⟩ := j.property.1
    obtain ⟨w,hw⟩ := j.property.2
    have h := (hx j.val ⟨v,hv⟩).trans (hy j.val ⟨w,hw⟩).symm
    simpa only [sharedRowCode, sharedColCode, dif_pos j.property.1, dif_pos j.property.2] using h

/-- Product of the dimensions of the indices touching both sides of the cut. -/
def crossingDimension : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => meetsLeft S C j ∧ meetsRight S C j), d j

theorem crossing_labels_card :
    Fintype.card (CrossingLabels S d C) = crossingDimension S d C := by
  unfold CrossingLabels crossingDimension
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (Finset.prod_subtype _ (fun j => by simp) d).symm

variable [Fintype V]

/-- Exact rank of the full cut, with no requirement that the supports be
distinct and no requirement that either cut side have an internal index. -/
theorem shared_index_cut_rank (hd : ∀ j, 0 < d j) :
    (sharedIndexCut S d C).rank = crossingDimension S d C := by
  letI : Nonempty (LeftLabels S d C) := ⟨fun j => ⟨0, hd j.val⟩⟩
  letI : Nonempty (RightLabels S d C) := ⟨fun j => ⟨0, hd j.val⟩⟩
  exact (identity_blocks_rank (sharedRowEmbedding S d C) (sharedColEmbedding S d C)
    (sharedIndexCut S d C) (shared_index_identity_block S d C hd)
    (shared_index_padding_zero S d C)).trans (crossing_labels_card S d C)

/-- Squared Frobenius norm of the product cut as the number of internal
assignment pairs times the number of crossing assignments. -/
theorem shared_index_cut_energy (hd : ∀ j, 0 < d j) :
    (∑ x, ∑ y, (sharedIndexCut S d C x y)^2) =
      (Fintype.card (LeftLabels S d C) : ℝ) * Fintype.card (RightLabels S d C) *
        crossingDimension S d C := by
  rw [← crossing_labels_card S d C]
  exact identity_blocks_energy (sharedRowEmbedding S d C) (sharedColEmbedding S d C)
    (sharedIndexCut S d C) (shared_index_identity_block S d C hd)
    (shared_index_padding_zero S d C)

/-- Rank under a divisible error and a Frobenius error for an arbitrary product
of shared indices, with the crossing product computed directly from the supports. -/
theorem robust_shared_index_rank (hpos : ∀ j, 0 < d j)
    (Z G E : Matrix (SharedRows S d C) (SharedCols S d C) ℝ)
    (h : sharedIndexCut S d C = Z + G + E) {m D : ℕ} (hm : 1 < m) (hD : 0 < D)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / D)
    (hG : ∀ x y, ∃ g : ℤ, G x y = (m : ℝ) * g)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : ε < 1)
    (hE : (∑ x, ∑ y, (E x y)^2) ≤ ε^2 * ∑ x, ∑ y, (sharedIndexCut S d C x y)^2) :
    (1 - ε^2) * crossingDimension S d C *
      (Real.log m - Real.log (1 + ε / Real.sqrt (1 - ε^2))) /
      (Real.log m + Real.log D) ≤ (Z.rank : ℝ) := by
  letI : Nonempty (LeftLabels S d C) := ⟨fun j => ⟨0, hpos j.val⟩⟩
  letI : Nonempty (RightLabels S d C) := ⟨fun j => ⟨0, hpos j.val⟩⟩
  rw [← shared_index_cut_rank S d C hpos]
  exact robust_flattening_rank (sharedRowEmbedding S d C) (sharedColEmbedding S d C)
    (sharedIndexCut S d C) Z G E (shared_index_identity_block S d C hpos)
    (shared_index_padding_zero S d C) h hm hD hZ hG hε hu hE

/-- The dyadic bound with denominator 2^b, modulus 2^q and base-two logarithm. -/
theorem robust_shared_index_rank_dyadic (hpos : ∀ j, 0 < d j)
    (Z G E : Matrix (SharedRows S d C) (SharedCols S d C) ℝ)
    (h : sharedIndexCut S d C = Z + G + E) {q b : ℕ} (hq : 0 < q)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2^b)
    (hG : ∀ x y, ∃ g : ℤ, G x y = (2 : ℝ)^q * g)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : ε < 1)
    (hE : (∑ x, ∑ y, (E x y)^2) ≤ ε^2 * ∑ x, ∑ y, (sharedIndexCut S d C x y)^2) :
    (1 - ε^2) * crossingDimension S d C *
      ((q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε^2))) /
      ((q : ℝ) + b) ≤ (Z.rank : ℝ) := by
  have hm : 1 < (2 : ℕ)^q := one_lt_pow₀ (by decide) hq.ne'
  have hD : 0 < (2 : ℕ)^b := by positivity
  have hr := robust_shared_index_rank S d C hpos Z G E h hm hD
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hZ)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hG) hε hu hE
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hr
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine le_trans (le_of_eq ?_) hr
  have hp : 0 < (q : ℝ) + b := by positivity
  rw [Real.logb, ← add_mul, div_eq_div_iff hp.ne' (mul_pos hp hlog).ne']
  generalize Real.log (1 + ε / Real.sqrt (1 - ε^2)) = x
  field_simp
  ring

end

end TongWorld.ArithmeticCuts
