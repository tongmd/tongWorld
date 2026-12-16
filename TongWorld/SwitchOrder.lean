import TongWorld.PivotSwitch
import TongWorld.DuoMatch

/-! # Exact omission counts and cyclic choice at a maximum score -/

namespace TongWorld.ArithmeticCuts.Pencil.Duo
open Finset TriCut Module

/-- A word on a window of width m with exactly q omissions. -/
def Encoded (m q x : ℕ) : Prop :=
  ∃ L : Finset ℕ, L ⊆ Finset.range m ∧ L.card = q ∧
    ∀ i, x.testBit i = true ↔ i < m ∧ i ∉ L

private theorem encode_set (S : Finset ℕ) :
    ∃ x : ℕ, ∀ i, x.testBit i = true ↔ i ∈ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert k S _ ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨2^k ||| x,fun i => ?_⟩
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,hx,decide_eq_true_eq,mem_insert]
    exact or_congr eq_comm Iff.rfl

/-- Enlarge the true set of omissions to size q using positive indices.
This preserves the leading position whenever it is available. -/
theorem encode_tail {n R t m q : ℕ} {K : Type*} [Field K] {X : Submodule K (V n K)}
    (hn : n=t+m) (hq : R=t+q) (hk : R<n) (hx : n-R ≤ finrank K X)
    (ht : X ≤ tail n K t) :
    ∃ x, Encoded m q x ∧ Marks (Pivot X) t x ∧
      ((∃ i : Fin n, i.val=t ∧ Pivot X i) → x.testBit 0 = true) := by
  let D := (topMissing X (n-t)).image (fun i => i.val-t)
  have hd : D.card ≤ q := card_image_le.trans
    (by have := topMissing_rank (by omega : t ≤ n) ht; omega)
  have hd' : D ⊆ range m := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by omega)
  let U := D ∪ (range m).erase 0
  have hu : q ≤ U.card := by
    refine le_trans ?_ (card_le_card (subset_union_right (s₁:=D) (s₂:=(range m).erase 0)))
    rw [card_erase_of_mem (mem_range.mpr (by omega : 0 < m)),card_range]
    omega
  obtain ⟨L,hdL,hLu,hl⟩ := exists_subsuperset_card_eq (show D ⊆ U from subset_union_left) hd hu
  obtain ⟨x,hx⟩ := encode_set (range m \ L)
  simp only [mem_sdiff,mem_range] at hx
  refine ⟨x,⟨L,hLu.trans (union_subset hd' (erase_subset _ _)),hl,hx⟩,?_,?_⟩
  · intro j i hj hi
    by_contra he
    exact ((hx i).mp hi).2 (hdL (mem_image.mpr ⟨j,mem_topMissing.mpr ⟨by omega,he⟩,by omega⟩))
  · rintro ⟨j,hj,hp⟩
    refine (hx 0).mpr ⟨by omega, fun h => ?_⟩
    have hD := (mem_union.mp (hLu h)).resolve_right (by simp)
    obtain ⟨i,hi,he⟩ := mem_image.mp hD
    obtain ⟨ht',hne⟩ := mem_topMissing.mp hi
    have hij : i = j := Fin.ext (by omega)
    exact hne (hij.symm ▸ hp)

/-- A successful source may be selected in any cyclic orientation. -/
def Swappable (m q u : ℕ) : Prop :=
  ∀ {n t d : ℕ} {X Y Z : Fin n → Prop}, n=t+m → t=d+u → ∀ x y z : ℕ,
    Encoded m q x → Encoded m q y → Encoded m q z → x.testBit 0 = true →
    Marks X t x → Marks Y t y → Marks Z t z →
    Switch X Y Z d ∨ Switch Y Z X d ∨ Switch Z X Y d

theorem choose_level {m q u : ℕ} (score : ℕ → ℕ)
    (pos : ∀ x : ℕ, x.testBit 0 = true → 0 < score x)
    (best : ∀ {n t d : ℕ} {X Y Z : Fin n → Prop}, n=t+m → t=d+u → ∀ x y z : ℕ,
      Encoded m q x → Encoded m q y → Encoded m q z → 0 < score x →
      score y ≤ score x → score z ≤ score x → Marks X t x → Marks Y t y → Marks Z t z →
      Switch X Y Z d) : Swappable m q u := by
  intro n t d X Y Z hn ht x y z ex ey ez hx mx my mz
  have h := pos x hx
  rcases le_total (score y) (score x) with hxy | hyx
  · rcases le_total (score z) (score x) with hxz | hzx
    · exact .inl (best hn ht x y z ex ey ez h hxy hxz mx my mz)
    · exact .inr (.inr (best hn ht z x y ez ex ey (h.trans_le hzx) hzx (hxy.trans hzx) mz mx my))
  · rcases le_total (score z) (score y) with hyz | hzy
    · exact .inr (.inl (best hn ht y z x ey ez ex (h.trans_le hyx) hyz hyx my mz mx))
    · have hxz := hyx.trans hzy
      exact .inr (.inr (best hn ht z x y ez ex ey (h.trans_le hxz) hxz hzy mz mx my))

end TongWorld.ArithmeticCuts.Pencil.Duo
