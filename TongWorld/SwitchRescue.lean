import TongWorld.DuoGraph
import TongWorld.PivotSwitch

/-! # Shift certificates shared by a finite list of sources

A packet contributes the indices of the sources containing every required
displacement. The union of these sets must cover the list.
-/

namespace TongWorld.ArithmeticCuts.Pencil.Duo

private def column (src : List ℕ) (k : ℕ) : ℕ :=
  src.foldr (fun x acc => (acc <<< 1) ||| ((x >>> k) % 2^1)) 0

private def covered (src : List ℕ) (s m u y : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q+1, w =>
    if w % 32 = 0 then
      let a := w >>> 5 % 32
      let b := w >>> 10 % 32
      if 0 < a && a < b && b < m && paired m u y a b (w >>> 15 % 32) (w >>> 20 % 32)
      then (column src (s+a) &&& column src (s+b)) ||| covered src s m u y q (w >>> 25)
      else 0
    else
      let a := w % 32
      if a < m && alone m u y a false
      then column src (s+a) ||| covered src s m u y q (w >>> 5)
      else 0

/-- The low three bits count packets. A positive digit represents a single
shift, and zero introduces a pair with a cut and propagation depth. -/
def rescue (src : List ℕ) (s m u y w : ℕ) : Bool :=
  covered src s (m-s) (u+s) (y >>> s) (w % 8) (w >>> 3) == 2^src.length - 1

private theorem column_mem {src : List ℕ} {x : ℕ} (hx : x ∈ src) :
    ∃ i < src.length, ∀ k, (column src k).testBit i = x.testBit k := by
  induction src with
  | nil => simp at hx
  | cons a src ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · refine ⟨0, by simp, fun k => ?_⟩
      simp only [column, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp
    · obtain ⟨i,hi,hk⟩ := ih h
      refine ⟨i+1, by simpa using hi, fun k => ?_⟩
      simp only [column, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simpa using hk k

private theorem covered_ok {src : List ℕ} {m u s y w t n i q : ℕ} {X Y : Fin n → Prop}
    (hn : n = t+m) (hu : u ≤ m)
    (hx : ∀ a, a < m → (column src (s+a)).testBit i = true →
      ∃ j : Fin n, X j ∧ j.val = t+a)
    (hy : Marks Y t y)
    (hr : (covered src s m u y q w).testBit i = true) : Options X Y t u := by
  induction q generalizing w with
  | zero => simp [covered] at hr
  | succ q ih =>
    rw [covered] at hr
    split at hr
    · dsimp only at hr
      split at hr
      · rename_i h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨⟨ha,hab⟩,hb⟩,hp⟩ := h
        simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at hr
        rcases hr with ⟨hi,hj⟩ | hrest
        · obtain ⟨j,hj',hjv⟩ := hx _ (hab.trans hb) hi
          obtain ⟨k,hk,hkv⟩ := hx _ hb hj
          refine .inr ⟨j,k,hj',hk,by omega,by omega,?_⟩
          rw [hjv,hkv,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
          exact pair_ok hn le_rfl hy hu hab hp
        · exact ih hrest
      · simp at hr
    · rename_i hne
      dsimp only at hr
      split at hr
      · rename_i h
        simp only [alone,Bool.false_and,Bool.or_false,Bool.and_eq_true,decide_eq_true_eq] at h
        rw [Nat.testBit_or,Bool.or_eq_true] at hr
        rcases hr with hi | hrest
        · obtain ⟨j,hj,hjv⟩ := hx _ h.1 hi
          refine .inl ⟨j,hj,by omega,?_⟩
          rw [hjv,Nat.add_sub_cancel_left]
          exact single_ok hn le_rfl hy h.2 hu
        · exact ih hrest
      · simp at hr

/-- The list may include extra sources. Membership of the actual source
suffices to recover a successful shift after restricting the target. -/
theorem rescue_ok {src : List ℕ} {m u s y w x t n : ℕ} {X Y : Fin n → Prop}
    (hn : n = t+m) (hu : u+s ≤ m-s) (hx : Marks X t x) (hy : Marks Y t y)
    (hm : x ∈ src) (hr : rescue src s m u y w = true) : HighOptions X Y (t+s) (u+s) := by
  obtain ⟨i,hi,hcol⟩ := column_mem hm
  have hbit := congrArg (fun z : ℕ => z.testBit i) (beq_iff_eq.mp hr)
  simp only [Nat.testBit_two_pow_sub_one,hi,decide_true] at hbit
  refine covered_ok (t:=t+s) (by omega) hu ?_ ?_ hbit
  · intro a ha h
    rw [hcol] at h
    exact ⟨⟨t+s+a,by omega⟩,hx _ _ (by simp [Nat.add_assoc]) h,rfl⟩
  · intro j a hj h
    rw [Nat.testBit_shiftRight] at h
    exact ⟨by omega,hy _ _ (by omega) h⟩

end TongWorld.ArithmeticCuts.Pencil.Duo
