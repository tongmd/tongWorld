import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Deferred decisions. The reference measure is indexed by the number of minus
answers. Randomization (including the seed) is absorbed in accepted submasses. -/
open Finset Filter Real
open scoped Topology
noncomputable section
namespace Selection

def unread : ℕ → ℝ → ℝ
  | 0, s => s^2
  | n+1, s => (unread n (s+1) + unread n (s-1)) / 2

theorem unread_square (n : ℕ) (s : ℝ) : unread n s = s^2 + n := by
  induction n generalizing s with
  | zero => simp [unread]
  | succ n ih => rw [unread, ih, ih]; push_cast; ring

def weight (k j : ℕ) : ℝ := (k.choose j : ℝ) / 2^k

theorem weight_nonneg (k j : ℕ) : 0 ≤ weight k j := by unfold weight; positivity

theorem weights (k : ℕ) : ∑ j ∈ range (k+1), weight k j = 1 := by
  unfold weight
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

def score (k j : ℕ) : ℝ := ((k:ℝ) - 2*j)^2

def mass (k : ℕ) (a : ℕ → ℝ) := ∑ j ∈ range (k+1), a j

def moment (k : ℕ) (a : ℕ → ℝ) := ∑ j ∈ range (k+1), score k j * a j

def Allowed (k : ℕ) (a : ℕ → ℝ) :=
  ∀ j ∈ range (k+1), 0 ≤ a j ∧ a j ≤ weight k j

theorem score_le {k j : ℕ} (hj : j ∈ range (k+1)) : score k j ≤ (k:ℝ)^2 := by
  have h : (j:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  unfold score
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr h)]

theorem cap {k : ℕ} {a : ℕ → ℝ} (ha : Allowed k a) :
    moment k a - k * mass k a ≤ (k:ℝ)*(k-1)*mass k a := by
  have h : moment k a ≤ (k:ℝ)^2 * mass k a := by
    unfold moment mass
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (score_le hj) (ha j hj).1
  linarith

def cut (k : ℕ) (t θ : ℝ) (j : ℕ) :=
  if score k j > t then weight k j else if score k j = t then θ * weight k j else 0

theorem optimal {k : ℕ} {a : ℕ → ℝ} {t θ : ℝ} (ha : Allowed k a)
    (hp : mass k a = mass k (cut k t θ)) : moment k a ≤ moment k (cut k t θ) := by
  have h : moment k a - t * mass k a ≤ moment k (cut k t θ) - t * mass k (cut k t θ) := by
    unfold moment mass
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro j hj
    rw [← sub_mul, ← sub_mul]
    rcases lt_trichotomy (score k j) t with lt|eq|gt
    · simp only [cut, if_neg (not_lt.mpr lt.le), if_neg lt.ne]
      exact mul_le_mul_of_nonpos_left (ha j hj).1 (sub_nonpos.mpr lt.le)
    · simp [eq]
    · simp only [cut, if_pos gt]
      exact mul_le_mul_of_nonneg_left (ha j hj).2 (sub_nonneg.mpr gt.le)
  rw [hp] at h
  linarith


/-- The threshold exists even when the requested mass splits a tied level. -/
theorem threshold (k : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ t θ : ℝ, θ ∈ Set.Icc (0:ℝ) 1 ∧ Allowed k (cut k t θ) ∧ mass k (cut k t θ) = p := by
  let s := range (k+1)
  let tail := fun x : ℝ => ∑ j ∈ s, if x ≤ score k j then weight k j else 0
  obtain ⟨i,hi,hm⟩ := exists_min_image s (score k) ⟨0, by simp [s]⟩
  have h1 : p ≤ tail (score k i) := by
    refine hp'.trans (le_of_eq ((weights k).symm.trans ?_))
    exact sum_congr rfl fun j hj => (if_pos (hm j hj)).symm
  obtain ⟨b,hb,hmax⟩ := exists_max_image (s.filter fun j => p ≤ tail (score k j))
    (score k) ⟨i,mem_filter.mpr ⟨hi,h1⟩⟩
  let t := score k b
  let A := ∑ j ∈ s, if score k j > t then weight k j else 0
  let B := ∑ j ∈ s, if score k j = t then weight k j else 0
  have hA : A < p := by
    by_contra! h
    have he : (s.filter fun j => t < score k j).Nonempty := by
      by_contra hn
      have hz : A = 0 := sum_eq_zero fun j hj => if_neg fun hj' => hn ⟨j,mem_filter.mpr ⟨hj,hj'⟩⟩
      linarith
    obtain ⟨m,hm',hl⟩ := exists_min_image _ (score k) he
    have hle : A ≤ tail (score k m) := by
      apply sum_le_sum
      intro j hj
      split_ifs with hgt hs hs
      · exact le_rfl
      · exact (hs (hl j (mem_filter.mpr ⟨hj,hgt⟩))).elim
      · exact weight_nonneg _ _
      · exact le_rfl
    exact (not_lt.mpr (hmax m (mem_filter.mpr ⟨(mem_filter.mp hm').1,h.trans hle⟩)))
      (mem_filter.mp hm').2
  have hB : p ≤ A + B := by
    refine (mem_filter.mp hb).2.trans (le_of_eq ?_)
    unfold A B tail
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    change (if t ≤ score k j then _ else _) = _
    rcases lt_trichotomy (score k j) t with h|h|h
    · simp [h.ne, not_le.mpr h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.le, h.ne']
  have hpos : 0 < B := by linarith
  let θ := (p-A)/B
  have hθ : θ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩
  refine ⟨t,θ,hθ,?_,?_⟩
  · intro j _
    have hw := weight_nonneg k j
    unfold cut
    split_ifs
    · exact ⟨hw,le_rfl⟩
    · exact ⟨mul_nonneg hθ.1 hw, mul_le_of_le_one_left hw hθ.2⟩
    · exact ⟨le_rfl,hw⟩
  · calc
      _ = A + θ * B := by
        unfold A B mass
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        unfold cut
        split_ifs <;> first | ring1 | linarith
      _ = p := by unfold θ; rw [div_mul_cancel₀ _ hpos.ne']; ring
