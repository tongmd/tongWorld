import TongWorld.SwitchWalk
import TongWorld.SwitchSmall
import TongWorld.LongTree7
import TongWorld.LongTree8
import TongWorld.LongTie

/-! # Eleven positions from direct matching on longer suffixes -/

namespace TongWorld.ArithmeticCuts.Pencil.Duo
open Finset TriCut Module
open private fresh_count from TongWorld.DuoMatch
open private encode_set from TongWorld.SwitchOrder

variable {m u q n R t v : ℕ} {tie : Bool} {K : Type*} [Field K]

/-- A partial leaf may use only ordinary shifts. The top tie is available
on full leaves because omissions outside the window are recorded at its ends. -/
def LongWindow (m u q : ℕ) (tie : Bool) : Prop :=
  Checked (fun full y w => matching m u y (tie && full) (q+1) 0 w) m q 0

/-- Enlarge the set of omissions without changing the highest position. -/
private theorem encode_last (L : Finset ℕ) (hl : L ⊆ range m)
    (hL : L.card ≤ q) (hm : q < m) :
    ∃ x, Encoded m q x ∧ (∀ i, x.testBit i = true → i ∉ L) ∧
      (x.testBit (m-1) = false → m-1 ∈ L) := by
  let U := L ∪ (range m).erase (m-1)
  have hu : q ≤ U.card := by
    refine le_trans ?_ (card_le_card (subset_union_right (s₁:=L) (s₂:=(range m).erase (m-1))))
    rw [card_erase_of_mem (mem_range.mpr (by omega : m-1 < m)),card_range]
    omega
  obtain ⟨D,hLD,hDU,hd⟩ := exists_subsuperset_card_eq (show L ⊆ U from subset_union_left) hL hu
  obtain ⟨x,hx⟩ := encode_set (range m \ D)
  simp only [mem_sdiff,mem_range] at hx
  refine ⟨x,⟨D,hDU.trans (union_subset hl (erase_subset _ _)),hd,hx⟩,
    fun i hi h => ((hx i).mp hi).2 (hLD h),?_⟩
  intro h
  by_contra hno
  have hh : m-1 ∉ D := fun hD =>
    hno ((mem_union.mp (hDU hD)).resolve_right (by simp))
  have := (hx (m-1)).mpr ⟨by omega,hh⟩
  simp [h] at this

theorem long_options {X S : Submodule K (V n K)}
    (ht : t ≤ R) (hx : n-R ≤ finrank K X) (hs : n-R ≤ finrank K S)
    (hx' : X ≤ tail n K t) (hs' : S ≤ tail n K t) (htie : PreferMissing X S t)
    (hw : LongWindow m u q tie) (hm : q < m) (hmu : u ≤ m) (hu : v ≤ u)
    (hq : R-t ≤ q) (hl : t+m ≤ n) :
    Options (Pivot X) (Pivot S) t v := by
  let l := n-m
  have hn : n = l+m := by omega
  -- Earlier target omissions are recorded at zero.
  let L := (topMissing S (n-t)).image (fun i => i.val-l)
  have hL : L.card ≤ q := card_image_le.trans
    (by have := topMissing_rank (by omega : t ≤ n) hs'; omega)
  have hLm : L ⊆ range m := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by omega)
  obtain ⟨x,ex,hxL,htop⟩ := encode_last L hLm hL hm
  obtain ⟨full,y,z,hc,hy,hfull⟩ := walk_ok ex hw
  have mark : Marks (Pivot S) l y := by
    intro j i hj hi
    by_contra hne
    exact hxL i (hy i hi) (mem_image.mpr
      ⟨j,mem_topMissing.mpr ⟨by omega,hne⟩,by omega⟩)
  -- Later source omissions all forbid the last displacement.
  let M := (topMissing X (n-t)).image (fun i => min (i.val-t) (m-1))
  have hM : M.card ≤ q := card_image_le.trans
    (by have := topMissing_rank (by omega : t ≤ n) hx'; omega)
  have hit (a : ℕ) (ha : a < m) (h : a ∉ M) : Pivot X ⟨t+a,by omega⟩ := by
    by_contra hne
    exact h (mem_image.mpr ⟨⟨t+a,by omega⟩,mem_topMissing.mpr
      ⟨by simp; omega,hne⟩,by simp; omega⟩)
  by_contra bad
  have one (a : ℕ) (ha : 0 < a) (hb : a < m) (h : alone m u y a (tie && full) = true) :
      a ∈ M := by
    by_contra hno
    have hp := hit a hb hno
    simp only [alone,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
    rcases h with h|⟨⟨⟨⟨_,h₂⟩,ha'⟩,hzero⟩,hmiss⟩
    · apply bad
      refine .inl ⟨⟨t+a,by omega⟩,hp,by simp; omega,?_⟩
      simpa only [Nat.add_sub_cancel_left] using single_ok hn hu mark h hmu
    · rw [hfull h₂] at hmiss
      obtain ⟨j,hj,hv⟩ := mem_image.mp (htop hmiss)
      have htS : Pivot S ⟨t,by omega⟩ := by
        by_contra hne
        exact hxL 0 (hy 0 hzero) (mem_image.mpr
          ⟨⟨t,by omega⟩,mem_topMissing.mpr ⟨by simp; omega,hne⟩,by simp; omega⟩)
      have htX := htie ⟨t,by omega⟩ j rfl (by omega) htS (mem_topMissing.mp hj).2
      exact hno (mem_image.mpr ⟨j,mem_topMissing.mpr ⟨by omega,htX⟩,by omega⟩)
  have two (a b c r : ℕ) (ha : 0 < a) (hab : a < b) (hb : b < m)
      (h : paired m u y a b c r = true) : a ∈ M ∨ b ∈ M := by
    by_contra! hno
    apply bad
    refine .inr ⟨⟨t+a,by omega⟩,⟨t+b,by omega⟩,hit a (by omega) hno.1,hit b hb hno.2,
      by simp; omega,by simp; omega,?_⟩
    simpa only [Nat.add_sub_cancel_left] using pair_ok hn hu mark hmu hab h
  have hc' := fresh_count M one two hc M (fun _ h _ => h)
  omega

end TongWorld.ArithmeticCuts.Pencil.Duo

namespace TongWorld.ArithmeticCuts.Pencil
open Duo TriCut Module
variable {n R t d : ℕ}

set_option maxHeartbeats 900000

/-- Up to eight omissions, thirteen positions beyond the rank suffice. -/
theorem through_eight {K : Type*} [Field K] {X S : Submodule K (V n K)}
    (ht : t ≤ R) (hu : 2 ≤ t-d) (hq : R-t ≤ 8) (hk : R+13 ≤ n) (hr : R ≤ d+11)
    (hx : n-R ≤ finrank K X) (hs : n-R ≤ finrank K S)
    (hx' : X ≤ tail n K t) (hs' : S ≤ tail n K t) (htie : PreferMissing X S t) :
    Options (Pivot X) (Pivot S) t (t-d) := by
  by_cases h : R-t ≤ 6
  · exact small_eleven ht hu h (by omega) hr hx hs hx' hs' htie
  by_cases h₇ : R-t = 7
  · exact long_options ht hx hs hx' hs' htie
      (show LongWindow 20 4 7 false from long_7_checked)
      (by decide) (by decide) (by omega) (by omega) (by omega)
  exact long_options ht hx hs hx' hs' htie
    (show LongWindow 21 3 8 false from long_8_checked)
    (by decide) (by decide) (by omega) (by omega) (by omega)

theorem fold_eleven (K : Type*) [Field K] (hn : R+13 ≤ n) (hd : R ≤ d+11) :
    DuoCriterion n R d K := by
  intro t X S ht hu hx hs hx' hs' htie
  by_cases h : R-t ≤ 8
  · exact through_eight ht (by omega) h (by omega) hd hx hs hx' hs' htie
  exact long_options ht hx hs hx' hs' htie
    (show LongWindow 22 2 9 true from long_tie_checked)
    (by decide) (by decide) (by omega) (by omega) (by omega)

end TongWorld.ArithmeticCuts.Pencil
