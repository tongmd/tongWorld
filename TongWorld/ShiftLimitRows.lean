import TongWorld.ShiftLimitBase

/-! # Low coefficients and the four highest positions of a target row -/

namespace TongWorld.ArithmeticCuts.Pencil.ShiftLimit
open Module TriCut Finset

variable {n t l a b : ℕ} {K : Type*} [Field K]
variable {x y F G q : V n K}

def atN (x : V n K) (j : ℕ) : K := if hj : j < n then x ⟨j,hj⟩ else 0

@[simp] theorem atN_fin (x : V n K) (j : Fin n) : atN x j.val = x j := dif_pos j.isLt

@[simp] theorem atN_add (x y : V n K) (j : ℕ) :
    atN (x+y) j = atN x j + atN y j := by
  unfold atN
  split <;> simp

@[simp] theorem atN_sub (x y : V n K) (j : ℕ) :
    atN (x-y) j = atN x j - atN y j := by
  unfold atN
  split <;> simp

@[simp] theorem atN_smul (c : K) (x : V n K) (j : ℕ) :
    atN (c • x) j = c * atN x j := by
  unfold atN
  split <;> simp

@[simp] theorem atN_zero (j : ℕ) : atN (0 : V n K) j = 0 := by
  unfold atN
  split <;> simp

theorem atN_mono (K : Type*) [Field K] (ha : a < n) (b : ℕ) :
    atN (mono n K b) a = if a = b then 1 else 0 := by simp [atN,ha,mono]

theorem atN_shift (x : V n K) (ha : a < n) (hb : b ≤ a) :
    atN (prod (mono n K b) x) a = atN x (a-b) := by
  rw [atN,atN,dif_pos ha,dif_pos (by omega : a-b<n)]
  exact coeff_mono _ _ _ (by simp only; omega)

def sparse (l : ℕ) (F : V n K) : Prop := ∀ i : Fin n, 4 ≤ i.val → i.val < l+6 → F i = 0

def row (n t l : ℕ) (K : Type*) [Field K] := coords n K fun i =>
  i = t+1 ∨ i = t+3 ∨ t+l ≤ i

theorem target_row : target n t l K ≤ row n t l K := by
  intro x hx i hi
  exact hx i (by omega)

theorem top_target (hl : 7 ≤ l) (hn : n = t+2*l+6) (hx : x ∈ target n t l K)
    {a : ℕ} (ha : n ≤ a+4) : atN x a = 0 := by
  unfold atN
  split
  · apply hx
    simp only
    omega
  · rfl

def low (t : ℕ) (x : V n K) :=
  atN x (t+1) • mono n K 0 + atN x (t+3) • mono n K 2

theorem low_apply (x y : V n K) (ha : a < n) (ha' : 2 ≤ a) :
    atN (prod (low t x) y) a =
      atN x (t+1) * atN y a + atN x (t+3) * atN y (a-2) := by
  simp [low,LinearMap.add_apply,LinearMap.smul_apply,mono_zero,atN_shift y ha ha']

theorem low_tail (hn : n = t+2*l+6) (hx : x ∈ row n t l K) :
    x - prod (mono n K (t+1)) (low t x) ∈ tail n K (t+l) := by
  intro i hi
  have h : prod (mono n K (t+1)) (mono n K 2) = mono n K (t+3) := by
    funext j
    by_cases hj : j.val < t+1
    · rw [prod_tail (mono_order K (by omega : t+1<n)).1 (mono_order K (by omega : 2<n)).1
        j (by omega)]
      simp [mono, show j.val ≠ t+3 by omega]
    rw [← atN_fin (prod (mono n K (t+1)) (mono n K 2)) j,atN_shift (b:=t+1) _ j.isLt (by omega),atN_mono K (by omega)]
    simp only [mono,show j.val-(t+1)=2 ↔ j.val=t+3 by omega]
  rw [low,map_add,map_smul,map_smul,prod_comm _ (mono _ _ 0),mono_zero,h]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mono]
  split_ifs with ha hb
  · omega
  · rw [←ha, atN_fin]
    ring
  · rename_i h₃
    rw [←h₃,atN_fin]
    ring
  · rw [hx i (by omega)]
    ring

theorem sparse_shift (hF : sparse l F) {j : Fin n} (h₁ : 6 ≤ j.val) (h₂ : j.val < l+6) :
    prod F (low t x) j = 0 := by
  rw [prod_comm,← atN_fin (prod (low t x) F) j,low_apply _ _ j.isLt (by omega),atN_fin,hF j (by omega) h₂]
  have : atN F (j.val-2) = 0 := by
    rw [atN,dif_pos (by omega)]
    apply hF <;> simp only <;> omega
  rw [this,mul_zero,mul_zero,add_zero]

/-- Eliminating the low terms of both factors leaves a relation starting at l+6. -/
theorem syzygy (hn : n = t+2*l+6) (hl : 7 ≤ l) (hF : sparse l F) (hG : sparse l G)
    (hx : x ∈ row n t l K) (hy : y ∈ row n t l K) (he : prod F y = prod G x) :
    prod F (low t y) - prod G (low t x) ∈ tail n K (l+6) := by
  have hm (f z : V n K) (hz : z ∈ row n t l K) :
      prod f (z - prod (mono n K (t+1)) (low t z)) ∈ tail n K (t+l) := by
    have h0 : f ∈ tail n K 0 := fun i hi => by omega
    simpa using prod_tail h0 (low_tail hn hz)
  have hh := (tail n K (t+l)).sub_mem (hm G x hx) (hm F y hy)
  rw [map_sub,map_sub,prod_swap G,prod_swap F,he,sub_sub_sub_cancel_left,←map_sub] at hh
  have ha := tails (b:=l-1) (mono_order K (by omega : t+1<n))
    (by rw [show t+1+(l-1)=t+l by omega]; exact hh) (by omega)
  intro i hi
  by_cases hi' : i.val < l-1
  · exact ha i hi'
  rw [Pi.sub_apply,sparse_shift hF (by omega) hi,sparse_shift hG (by omega) hi,sub_self]

/-- Multiplication by a low factor has no contribution at the very top. -/
theorem sparse_top (hl : 7 ≤ l) (hn : n = t+2*l+6) (hF : sparse l F)
    (hx : x ∈ tail n K (t+l)) (hx' : x ∈ target n t l K) :
    atN (prod F x) (n-1) = 0 := by
  rw [atN,dif_pos (by omega),prod_apply]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  simp only
  split
  · by_cases hj : j.val < t+l
    · rw [hx j hj,mul_zero]
    by_cases hj' : n ≤ j.val+4
    · rw [←atN_fin x j,top_target hl hn hx' hj',mul_zero]
    rw [hF i (by omega) (by omega),zero_mul]
  · rfl

end TongWorld.ArithmeticCuts.Pencil.ShiftLimit
