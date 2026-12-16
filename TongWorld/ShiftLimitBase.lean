import TongWorld.MiddleChoice

/-! # Coordinate subspaces and truncated multiplication for the shift obstruction -/

namespace TongWorld.ArithmeticCuts.Pencil.ShiftLimit
open Module TriCut Finset

variable {n t l a b : ℕ} {K : Type*} [Field K]
variable {x y : V n K}

def coords (n : ℕ) (K : Type*) [Field K] (P : ℕ → Prop) : Submodule K (V n K) where
  carrier := {x | ∀ i : Fin n, ¬ P i.val → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

/-- Four initial positions and a final interval of length l. -/
def source (n t l : ℕ) (K : Type*) [Field K] := coords n K fun i =>
  (t ≤ i ∧ i < t+4) ∨ t+l+6 ≤ i

/-- Two isolated positions and an interval ending four places before the top. -/
def target (n t l : ℕ) (K : Type*) [Field K] := coords n K fun i =>
  i = t+1 ∨ i = t+3 ∨ (t+l ≤ i ∧ i+5 ≤ n)

def mono (n : ℕ) (K : Type*) [Field K] (j : ℕ) : V n K :=
  fun i => if i.val = j then 1 else 0

theorem mono_order (K : Type*) [Field K] (ha : a < n) : AtOrder (mono n K a) a :=
  ⟨fun i hi => if_neg (ne_of_lt hi), ⟨a,ha⟩, rfl, by simp [mono]⟩

theorem coeff_mono (x : V n K) (i j : Fin n) (h : a+i.val = j.val) :
    prod (mono n K a) x j = x i := by
  let r : Fin n := ⟨a,by omega⟩
  rw [prod_apply, sum_eq_single_of_mem r (mem_univ _)]
  · rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [mono,r,h]
    · intro p _ hp
      rw [if_neg (by dsimp [r]; omega)]
  · intro p _ hp
    have : p.val ≠ a := fun e => hp (Fin.ext e)
    simp [mono,this]

theorem mono_zero (x : V n K) : prod (mono n K 0) x = x :=
  funext fun i => coeff_mono x i i (zero_add _)

theorem prod_assoc (x y z : V n K) : prod (prod x y) z = prod x (prod y z) := by
  rw [prod_comm _ z,prod_swap,prod_comm z]

theorem inj_unit (hx : AtOrder x 0) : Function.Injective (prod x) := by
  intro y z he
  have hm : y-z ∈ LinearMap.ker (prod x) := by rw [LinearMap.mem_ker,map_sub,he,sub_self]
  rw [prod_kernel hx,Nat.sub_zero] at hm
  exact sub_eq_zero.mp (funext fun i => hm i i.isLt)

theorem kill (h : n ≤ a+b) (hx : x ∈ tail n K a) (hy : y ∈ tail n K b) :
    prod x y = 0 := funext fun i => prod_tail hx hy i (by omega)

theorem tails (hx : AtOrder x a) (h : prod x y ∈ tail n K (a+b)) (hn : a+b ≤ n) :
    y ∈ tail n K b := by
  by_cases he : y = 0
  · rw [he]; exact Submodule.zero_mem _
  obtain ⟨c,hc⟩ := some_order he
  by_cases hcb : b ≤ c
  · exact tail_anti hcb hc.1
  obtain ⟨i,hi,hi'⟩ := (prod_order hx hc (by omega)).2
  exact (hi' (h i (by omega))).elim

theorem coord_rank (P : ℕ → Prop) (K : Type*) [Field K]
    (e : Fin a → Fin n) (he : Function.Injective e)
    (hp : ∀ i, P (e i).val) (hf : ∀ j : Fin n, P j.val → ∃ i, e i = j) :
    finrank K (coords n K P) = a := by
  classical
  let L : coords n K P →ₗ[K] V a K :=
    { toFun := fun x i => x.val (e i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hbi : Function.Bijective L := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      funext j
      by_cases h : P j.val
      · obtain ⟨i,rfl⟩ := hf j h
        exact congrFun hxy i
      rw [x.property j h,y.property j h]
    · intro v
      refine ⟨⟨Function.extend e v 0,?_⟩,?_⟩
      · intro j hj
        have h : ¬∃ i, e i = j := by rintro ⟨i,rfl⟩; exact hj (hp i)
        simp [Function.extend,h]
      · funext i
        exact he.extend_apply v _ _
  simpa [V] using (LinearEquiv.ofBijective L hbi).finrank_eq

theorem source_rank (K : Type*) [Field K] (hn : n = t+2*l+6) :
    finrank K (source n t l K) = l+4 := by
  let e (i : Fin (l+4)) : Fin n :=
    ⟨if i.val < 4 then t+i.val else t+l+2+i.val, by split <;> omega⟩
  apply coord_rank _ _ e
  · intro i j h
    have := congrArg Fin.val h
    simp only [e] at this
    split_ifs at this <;> omega
  · intro i
    simp only [e]
    split <;> omega
  · intro j hj
    rcases hj with h | h
    · exact ⟨⟨j.val-t,by omega⟩,Fin.ext (by simp only [e]; split <;> omega)⟩
    · exact ⟨⟨j.val-(t+l+2),by omega⟩,Fin.ext (by simp only [e]; split <;> omega)⟩

theorem target_rank (K : Type*) [Field K] (hn : n = t+2*l+6) (hl : 7 ≤ l) :
    finrank K (target n t l K) = l+4 := by
  let e (i : Fin (l+4)) : Fin n :=
    ⟨if i.val = 0 then t+1 else if i.val = 1 then t+3 else t+l+(i.val-2),
      by split_ifs <;> omega⟩
  apply coord_rank _ _ e
  · intro i j h
    have := congrArg Fin.val h
    simp only [e] at this
    split_ifs at this <;> omega
  · intro i
    simp only [e]
    split_ifs <;> omega
  · intro j hj
    rcases hj with h | h | h
    · exact ⟨⟨0,by omega⟩,Fin.ext (by simp only [e]; split_ifs <;> omega)⟩
    · exact ⟨⟨1,by omega⟩,Fin.ext (by simp [e]; omega)⟩
    · exact ⟨⟨j.val-(t+l)+2,by omega⟩,Fin.ext (by simp [e,show j.val - (t+l) + 2 ≠ 1 by omega]; omega)⟩

end TongWorld.ArithmeticCuts.Pencil.ShiftLimit
