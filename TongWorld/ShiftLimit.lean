import TongWorld.ShiftLimitLow
import TongWorld.DuoOption
import TongWorld.DuoReach

/-! # Failure of unrestricted shift selection at the balanced boundary

For n = 2k+d, R = k+d, k ≥ 11, put l = k-4 and t = d+2.
The two coordinate spaces have dimension k. The source is the unique space
of order t in a triple with two copies of the target. Even arbitrary choices
of f and g over any field fail to reach the two highest positions when
f has order t. The conclusion concerns this choice of source and order.
-/

namespace TongWorld.ArithmeticCuts.Pencil.ShiftLimit
open Module TriCut

variable {n t l R d : ℕ} {K : Type*} [Field K]

theorem source_mono : mono n K t ∈ source n t l K := by
  intro i hi
  exact if_neg (by omega)

theorem target_tail : target n t l K ≤ tail n K t := by
  intro x hx i hi
  exact hx i (by omega)

theorem target_strict (hl : 7 ≤ l) : target n t l K ≤ tail n K (t+1) := by
  intro x hx i hi
  exact hx i (by omega)

theorem prefer (hl : 7 ≤ l) : PreferMissing (source n t l K) (target n t l K) t := by
  intro i j hi _ h
  obtain ⟨x,hx,hx'⟩ := h
  exact (hx'.1 (target_strict hl hx i (by omega))).elim

theorem no_options (K : Type*) [Field K] (hn : n = t+2*l+6) (hl : 7 ≤ l) :
    ¬ Options (Pivot (source n t l K)) (Pivot (target n t l K)) t 2 := by
  have hf := mono_order K (by omega : t<n)
  rintro (⟨i,hi,hti,hp⟩ | ⟨i,j,hi,hj,hti,hij,hp⟩)
  · obtain ⟨g,hg,hgi⟩ := pivot_order.mp hi
    apply not_reaches hn hl source_mono hg hf
    apply reach_pivots
    intro j hj
    by_cases h : Pivot (target n t l K) j
    · obtain ⟨y,hy,ho⟩ := h
      exact ⟨y,Submodule.mem_sup_left hy,ho⟩
    obtain ⟨b,hb,he⟩ := hp j hj h
    exact shifted_pivot hf hgi target_tail hb (by omega)
  · obtain ⟨g,hg,hgi⟩ := pivot_order.mp hi
    obtain ⟨g',hg',hgj⟩ := pivot_order.mp hj
    have hline : lineVec g g' ∈ source n t l (RatFunc K) := by
      intro a ha
      simp [lineVec,hg a ha,hg' a ha]
    have hlift : ∀ v ∈ target n t l K, paramVec v ∈ target n t l (RatFunc K) := by
      intro v hv a ha
      simp [paramVec,hv a ha]
    have he : paramVec (mono n K t) = mono n (RatFunc K) t := by
      funext a
      simp [paramVec,mono,apply_ite RatFunc.C]
    apply not_reaches hn hl source_mono hline (mono_order _ (by omega))
    rw [←he]
    refine pair_reaches (a:=i.val-t) (b:=j.val-t) target_tail hf ?_ ?_ (by omega) hlift hp
    · rwa [Nat.add_sub_of_le hti.le]
    · rwa [Nat.add_sub_of_le (hti.trans hij).le]

theorem not_duo (K : Type*) [Field K] (hk : 11 ≤ n-R) (hr : n-R = R-d) :
    ¬ DuoCriterion n R d K := by
  intro h
  let l := n-R-4
  have hl : 7 ≤ l := by dsimp [l]; omega
  have hn : n = (d+2)+2*l+6 := by dsimp [l]; omega
  apply no_options K hn hl
  have hx := source_rank K hn
  have hy := target_rank K hn hl
  have ho := h (t:=d+2) (X:=source n (d+2) l K) (S:=target n (d+2) l K)
    (by omega) le_rfl (by omega) (by omega) source_tail target_tail (prefer hl)
  rwa [show d+2-d=2 by omega] at ho

end TongWorld.ArithmeticCuts.Pencil.ShiftLimit
