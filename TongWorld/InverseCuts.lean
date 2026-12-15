import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Pairwise ranges and normalized costs of finite cut mixtures

Run from the TongWorld repository root with
`lake env lean TongWorld/InverseCuts.lean`.

A cut is represented by its binary labels.  No graph, submodularity or choice of
embedding dimension is required.  The statements concern finite nonnegative
mixtures.  The Gaussian representation of tensor costs is outside this file.
-/

noncomputable section
open scoped Classical

namespace TongWorld.InverseCuts

variable {V C : Type*}

/-- A labelled collection of cuts distinguishing every pair of distinct sites. -/
structure Family (V C : Type*) where
  bit : C → V → Bool
  separates : ∀ i j, i ≠ j → ∃ c, bit c i ≠ bit c j

variable [Fintype C] (K : Family V C) (f : C → ℝ)

def separating (i j : V) : Finset C :=
  Finset.univ.filter fun c => K.bit c i ≠ K.bit c j

@[simp] theorem mem_separating {i j : V} {c : C} :
    c ∈ separating K i j ↔ K.bit c i ≠ K.bit c j := by simp [separating]

theorem separating_nonempty {i j : V} (h : i ≠ j) :
    (separating K i j).Nonempty := by
  obtain ⟨c, hc⟩ := K.separates i j h
  exact ⟨c, (mem_separating K).2 hc⟩

/-- Minimum price on separating cuts, with an auxiliary zero on the diagonal. -/
def strength (i j : V) : ℝ :=
  if h : i ≠ j then (separating K i j).inf' (separating_nonempty K h) f else 0

def radius (i j : V) : ℝ := (strength K f i j)⁻¹

theorem witness {i j : V} (h : i ≠ j) :
    ∃ c, K.bit c i ≠ K.bit c j ∧ strength K f i j = f c := by
  obtain ⟨c, hc, he⟩ := Finset.exists_mem_eq_inf' (separating_nonempty K h) f
  exact ⟨c, (mem_separating K).1 hc, by simpa only [strength, dif_pos h] using he⟩

theorem strength_le {i j : V} {c : C} (hc : K.bit c i ≠ K.bit c j) :
    strength K f i j ≤ f c := by
  have hij : i ≠ j := fun h => hc (congrArg (K.bit c) h)
  rw [strength, dif_pos hij]
  exact Finset.inf'_le f ((mem_separating K).2 hc)

theorem strength_pos (hf : ∀ c, 0 < f c) {i j : V} (h : i ≠ j) :
    0 < strength K f i j := by
  obtain ⟨c, _, he⟩ := witness K f h
  exact he.symm ▸ hf c

theorem radius_pos (hf : ∀ c, 0 < f c) {i j : V} (h : i ≠ j) :
    0 < radius K f i j := inv_pos.mpr (strength_pos K f hf h)

@[simp] theorem radius_self (i : V) : radius K f i i = 0 := by simp [radius, strength]

theorem radius_symm (i j : V) : radius K f i j = radius K f j i := by
  by_cases h : i = j
  · subst j
    rfl
  obtain ⟨c, hc, ec⟩ := witness K f h
  obtain ⟨d, hd, ed⟩ := witness K f (Ne.symm h)
  have he : strength K f i j = strength K f j i :=
    le_antisymm ((strength_le K f hd.symm).trans_eq ed.symm)
      ((strength_le K f hc.symm).trans_eq ec.symm)
  exact congrArg Inv.inv he

theorem radius_nonneg (hf : ∀ c, 0 < f c) (i j : V) : 0 ≤ radius K f i j := by
  rcases eq_or_ne i j with rfl | h
  · simp
  · exact (radius_pos K f hf h).le

theorem radius_ultrametric (hf : ∀ c, 0 < f c) (i j k : V) :
    radius K f i k ≤ max (radius K f i j) (radius K f j k) := by
  by_cases h : i = k
  · rw [h, radius_self]
    exact le_max_of_le_right (radius_nonneg K f hf j k)
  obtain ⟨c, hc, ec⟩ := witness K f h
  unfold radius
  rw [ec]
  by_cases e : K.bit c i = K.bit c j
  · have sep : K.bit c j ≠ K.bit c k := e ▸ hc
    have hjk : j ≠ k := fun eq => sep (congrArg (K.bit c) eq)
    exact le_max_of_le_right (inv_anti₀ (strength_pos K f hf hjk) (strength_le K f sep))
  · have hij : i ≠ j := fun eq => e (congrArg (K.bit c) eq)
    exact le_max_of_le_left (inv_anti₀ (strength_pos K f hf hij) (strength_le K f e))

/-- Weighted sum for either a price schedule or a demand schedule. -/
def bill (a : C → ℝ) : ℝ := ∑ c, a c * f c

/-- The demand of one pair across a cut. -/
def split (i j : V) (c : C) : ℝ := if K.bit c i ≠ K.bit c j then 1 else 0

/-- A mixture placing all weight on a single cut. -/
def single (c : C) (w : ℝ) (d : C) : ℝ := if d = c then w else 0

omit [Fintype C] in
theorem single_nonneg (c : C) {w : ℝ} (hw : 0 ≤ w) : ∀ d, 0 ≤ single c w d :=
  fun d => by unfold single; split <;> simp [hw]

@[simp] theorem bill_single (c : C) (w : ℝ) : bill f (single c w) = w * f c := by
  simp [bill, single, ite_mul]

theorem bill_lower (b : C → ℝ) (r : ℝ) (h : ∀ c, r * b c ≤ f c)
    {a : C → ℝ} (ha : ∀ c, 0 ≤ a c) : r * bill b a ≤ bill f a := by
  unfold bill
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h c) (ha c)

/-- The complete equality condition for a linear lower certificate. -/
theorem bill_tight_iff (b : C → ℝ) (r : ℝ) (h : ∀ c, r * b c ≤ f c)
    {a : C → ℝ} (ha : ∀ c, 0 ≤ a c) :
    bill f a = r * bill b a ↔ ∀ c, 0 < a c → f c = r * b c := by
  let slack := fun c => a c * f c - r * (a c * b c)
  have hs : ∀ c ∈ (Finset.univ : Finset C), 0 ≤ slack c := by
    intro c _
    unfold slack
    rw [sub_nonneg, mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (h c) (ha c)
  have hh : bill f a - r * bill b a = ∑ c, slack c := by
    simp only [bill, slack, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← sub_eq_zero, hh, Finset.sum_eq_zero_iff_of_nonneg hs]
  constructor
  · intro ht c hc
    have he := ht c (Finset.mem_univ c)
    unfold slack at he
    rw [sub_eq_zero, mul_left_comm r] at he
    exact mul_left_cancel₀ hc.ne' he
  · intro ht c _
    unfold slack
    rcases (ha c).eq_or_lt with h0 | hp
    · simp [← h0]
    · rw [ht c hp, mul_left_comm r, sub_self]

theorem split_certificate (hf : ∀ c, 0 < f c) {i j : V} (c : C) :
    strength K f i j * split K i j c ≤ f c := by
  by_cases h : K.bit c i ≠ K.bit c j
  · simpa [split, h] using strength_le K f h
  · simpa only [split, if_neg h, mul_zero] using (hf c).le

/-- The aggregate separation is bounded by the reciprocal minimum cut. -/
theorem separation_bound (hf : ∀ c, 0 < f c) (i j : V)
    {a : C → ℝ} (ha : ∀ c, 0 ≤ a c) (hbudget : bill f a ≤ 1) :
    bill (split K i j) a ≤ radius K f i j := by
  rcases eq_or_ne i j with rfl | h
  · simp [bill, split]
  have h₁ := bill_lower f _ _ (split_certificate K f hf (i := i) (j := j)) ha
  rw [radius, ← one_div, le_div_iff₀ (strength_pos K f hf h), mul_comm]
  exact h₁.trans hbudget

/-- Each pair separately attains its upper bound, with one cut off the diagonal. -/
theorem separation_max (hf : ∀ c, 0 < f c) (i j : V) :
    IsGreatest {d : ℝ | ∃ a : C → ℝ, (∀ c, 0 ≤ a c) ∧ bill f a ≤ 1 ∧
      bill (split K i j) a = d} (radius K f i j) := by
  constructor
  · rcases eq_or_ne i j with rfl | h
    · exact ⟨fun _ => 0, by simp, by simp [bill], by simp [bill]⟩
    obtain ⟨c, hc, he⟩ := witness K f h
    refine ⟨single c (f c)⁻¹, single_nonneg c (inv_pos.mpr (hf c)).le, ?_, ?_⟩
    · rw [bill_single, inv_mul_cancel₀ (hf c).ne']
    · simp [radius, he, split, hc]
  · rintro d ⟨a, ha, hb, rfl⟩
    exact separation_bound K f hf i j ha hb

/-- With unit demand the cheapest mixture has a single-cut representative.
The assertion also supplies the lower certificate used by `bill_tight_iff`. -/
theorem normalized_min (hf : ∀ c, 0 < f c) (b : C → ℝ)
    (hb : ∀ c, 0 ≤ b c) (hpos : ∃ c, 0 < b c) :
    ∃ c, 0 < b c ∧ (∀ d, (f c / b c) * b d ≤ f d) ∧
      IsLeast {x : ℝ | ∃ a : C → ℝ, (∀ d, 0 ≤ a d) ∧ bill b a = 1 ∧
        bill f a = x} (f c / b c) := by
  let t := Finset.univ.filter fun c => 0 < b c
  have ht (c : C) : c ∈ t ↔ 0 < b c := by simp [t]
  have hne : t.Nonempty := by
    obtain ⟨c, hc⟩ := hpos
    exact ⟨c, (ht c).2 hc⟩
  obtain ⟨c, hc, hmin⟩ := t.exists_min_image (fun d => f d / b d) hne
  have hbc := (ht c).1 hc
  have cert : ∀ d, (f c / b c) * b d ≤ f d := by
    intro d
    rcases (hb d).eq_or_lt with hd | hd
    · simpa only [← hd, mul_zero] using (hf d).le
    · exact (le_div_iff₀ hd).mp (hmin d ((ht d).2 hd))
  refine ⟨c, hbc, cert, ?_, ?_⟩
  · refine ⟨single c (b c)⁻¹, single_nonneg c (inv_pos.mpr hbc).le, ?_, ?_⟩
    · rw [bill_single, inv_mul_cancel₀ hbc.ne']
    · rw [bill_single, div_eq_mul_inv, mul_comm]
  · rintro x ⟨a, ha, hd, rfl⟩
    simpa only [hd, mul_one] using bill_lower f b _ cert ha

/-- Taking a minimum does not amplify an absolute perturbation of the prices. -/
theorem strength_stable (g : C → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ c, |f c - g c| ≤ ε) (i j : V) :
    |strength K f i j - strength K g i j| ≤ ε := by
  rcases eq_or_ne i j with rfl | h
  · simpa [strength] using hε
  obtain ⟨c, hc, ec⟩ := witness K f h
  obtain ⟨d, hd, ed⟩ := witness K g h
  rw [abs_sub_le_iff]
  constructor
  · rw [ed]
    exact (sub_le_sub (strength_le K f hd) le_rfl).trans (abs_sub_le_iff.mp (he d)).1
  · rw [ec]
    exact (sub_le_sub (strength_le K g hc) le_rfl).trans (abs_sub_le_iff.mp (he c)).2

/-- Reciprocal stability for a positive reference floor and strictly smaller noise. -/
theorem radius_stable (g : C → ℝ) {ε m : ℝ} (hε : 0 ≤ ε) (hem : ε < m)
    (hm : ∀ c, m ≤ f c) (he : ∀ c, |f c - g c| ≤ ε) (i j : V) :
    |radius K f i j - radius K g i j| ≤ ε / (m * (m - ε)) := by
  have hm₀ : 0 < m := hε.trans_lt hem
  have hden := mul_pos hm₀ (sub_pos.mpr hem)
  rcases eq_or_ne i j with rfl | h
  · simpa using div_nonneg hε hden.le
  have hs := strength_stable K f g hε he i j
  obtain ⟨c, _, ec⟩ := witness K f h
  have hu : m ≤ strength K f i j := ec.symm ▸ hm c
  have hv : m - ε ≤ strength K g i j := by linarith [(abs_sub_le_iff.mp hs).1]
  have hp := hm₀.trans_le hu
  have hq := (sub_pos.mpr hem).trans_le hv
  have hx : radius K f i j - radius K g i j =
      (strength K g i j - strength K f i j) / (strength K f i j * strength K g i j) := by
    unfold radius
    field_simp [hp.ne', hq.ne']
  rw [hx, abs_div, abs_of_pos (mul_pos hp hq), abs_sub_comm]
  exact div_le_div₀ hε hs hden (mul_le_mul hu hv (sub_pos.mpr hem).le hp.le)

end TongWorld.InverseCuts
