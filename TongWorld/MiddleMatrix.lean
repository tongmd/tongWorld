import TongWorld.MiddleSide
import TongWorld.MiddleMinor
import TongWorld.MiddleAffine

/-! # Combining the two kernel targets in one matrix -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix TriCut

variable {n t u : ℕ} {K : Type*} [Field K] {A B : Table n K} {f g h : V n K}

private theorem at_pivot (ht : t ≤ n) {x : Slot n → K} (h : RowsReady x)
    (i : Fin (n-t) ⊕ Fin (n-t)) : x (twoIndex ht i) = 0 := by
  cases i with
  | inl i => exact congrFun h.1 _
  | inr i => exact congrFun h.2 _

private theorem pulse_entry (hu : u ≤ n) (i j : Fin u) :
    pulse K hu i (Fin.castLE hu j) = if j = i then 1 else 0 := by
  by_cases he : j = i
  · subst j; simp [pulse]
  · have ht : Fin.castLE hu j ≠ Fin.castLE hu i :=
      fun h => he (Fin.ext (congrArg (@Fin.val n) h))
    rw [if_neg he,pulse,Pi.single_eq_of_ne ht]

variable [NeZero n]

/-- Independent multipliers give a rank bound over a rational function
field. The two witnesses have the same first and third slots at both
endpoints. The middle slot changes just enough to clear the pivot. -/
theorem two_targets (hs : Splits A B) (hf : f ∈ null A) (hg : g ∈ null A)
    (hh : h ∈ null A) (ht : AtOrder f t) (hu : u ≤ t)
    (hy : Reaches (null (turn A)) f g u)
    (hz : Reaches (null (turn (turn A))) f h u) :
    2*(n-t) + 2*u ≤ (affine (testBlock B f g) (testBlock B f h)).rank := by
  have hn : t ≤ n := by obtain ⟨i,rfl,_⟩ := ht.2; omega
  have hi := hu.trans hn
  let z (i : Fin u) := reverse (pulse K hi i)
  have hz' (i : Fin u) : z i ∈ tail n K (n-t) :=
    fun j hj => topPulse (K:=K) hi i j (by omega)
  choose v hv hv' using fun i : Fin u => hy (z i) (topPulse hi i)
  choose w hw hw' using fun i : Fin u => hz (-z i) ((tail n K (n-u)).neg_mem (topPulse hi i))
  let L (q : V n K) := Matrix.of fun i => liftSlots f q (z i) (v i)
  let D (q : V n K) := Matrix.of fun x i => liftSlots f q (-z i) (w i) x
  let M := testBlock B f
  have left (q : V n K) (hq : q ∈ null A) (i : Fin u) :
      RowsReady (fun j => (L q * M q) i j) :=
    left_ready hs hf hq ht (hz' i) (hv i)
  have right (q : V n K) (hq : q ∈ null A) (j : Fin u) :
      RowsReady (fun i => (M q * D q) i j) :=
    right_ready hs hf hq ht ((tail n K (n-t)).neg_mem (hz' j)) (hw j)
  have ls (i : Fin u) : part (fun j => (L g * M g) i j) 2 = pulse K hi i :=
    left_end hs hg (hv' i)
  have rs (j : Fin u) : part (fun i => (M h * D h) i j) 2 = pulse K hi j :=
    right_end hs hh (hw' j)
  have lhs (q : V n K) : L g * M g * D q = 0 := by
    ext i j
    exact lift_orthogonal (w:=w j) (z':=-z j) q ht hu hi i (left g hg i) (ls i)
  have rhs : L h * M h * D h = 0 := by
    rw [Matrix.mul_assoc]
    ext i j
    change liftSlots f h (z i) (v i) ⬝ᵥ (fun k => (M h * D h) k j) = 0
    rw [dotProduct_comm]
    exact lift_orthogonal (w:=v i) (z':=z i) h ht hu hi j (right h hh j) (rs j)
  have clear (q : V n K) (hq : q ∈ null A) : L q * M q * (D h - D g) = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨a,k⟩ _
    fin_cases a
    · simp [D,liftSlots]
    · exact mul_eq_zero_of_left (congrFun (left q hq i).2 k) _
    · simp [D,liftSlots]
  obtain ⟨hp,hp'⟩ := two_minor hn hs hf ht (slice B g) (slice B h) (slice B (Pi.single 0 1))
  rw [two_mul (n-t),← Fintype.card_fin (n-t),← Fintype.card_sum]
  refine affine_rank (twoIndex hn) (lastIndex hi) (M g) (M h) (L g) (L h) (D g) (D h)
    ?_ ?_ ?_ ?_ ?_ ?_ (lhs g) rhs (clear g hg) (clear h hh) ?_ ?_ hp hp'
  · ext i j; exact at_pivot hn (right g hg j) i
  · ext i j; exact at_pivot hn (right h hh j) i
  · ext i j; exact at_pivot hn (left g hg i) j
  · ext i j; exact at_pivot hn (left h hh i) j
  · ext i j; exact left_quadratic B f g h (z i) (v i) j
  · ext i j; exact right_quadratic B f g h (-z j) (w j) i
  · ext i j
    simp only [Matrix.one_apply,eq_comm (a:=i)]
    rw [← pulse_entry hi i j]
    exact congrFun (ls i) _
  · ext i j
    rw [Matrix.one_apply,← pulse_entry hi j i]
    exact congrFun (rs j) _

end TongWorld.ArithmeticCuts.Pencil
