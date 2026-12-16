import TongWorld.EvenProfile
import TongWorld.EvenRows
import TongWorld.OddDetect

/-! # Detecting a minor from the upper half of the leading positions -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix

variable {n k c r s : ℕ} {K : Type*} [Field K] {A B : Table n K}

/-- The extra tests only concern the two configurations of middle and
last coordinates specified in HighModes. -/
def HighDetect (c r s : ℕ) (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ {A B : Table n K}, Splits A B → HighModes c A →
    (flat A).rank ≤ r → (flat (turn A)).rank ≤ r → (flat (turn (turn A))).rank ≤ r →
    Detected s B ∨ Detected s (turn B) ∨ Detected s (turn (turn B))

/-- Choose k pivots in the upper half. Include the middle pivot when
it exists, and preserve the absence of the last pivot. -/
theorem high_marks [NeZero k] (ha : (flat A).rank + k ≤ n) (h : Above (orders A) c) :
    ∃ e : Fin k ↪o Fin n, c ≤ (e 0).val ∧ (LowAt c A → (e 0).val = c) ∧
      (NoTop A → ∀ i, (e i).val+1 < n) ∧ ∀ i, orders A (e i) := by
  have hk := NeZero.pos k
  have hex : ∃ e : Fin k ↪o Fin n,
      (LowAt c A → (e 0).val ≤ c) ∧ ∀ i, orders A (e i) := by
    by_cases hlo : LowAt c A
    · obtain ⟨e,he,hp⟩ := odd_marks ha hlo
      exact ⟨e,fun _ => he,hp⟩
    have hdim := kernel_size (flat A)
    obtain ⟨i,hi,_⟩ := pivot_many (P:=LinearMap.ker (flat A).vecMulLinear)
      (by omega) (Fin.elim0 : Fin 0 → Fin n)
    obtain ⟨e,_,hp⟩ := odd_marks ha (show LowAt n A from ⟨i,i.isLt.le,hi⟩)
    exact ⟨e,fun hl => (hlo hl).elim,hp⟩
  obtain ⟨e,he,hp⟩ := hex
  have hm := h (e 0) (hp 0)
  refine ⟨e,hm,fun hl => le_antisymm (he hl) hm,?_,hp⟩
  intro ht i
  have ht' : (e i).val+1 ≠ n := fun he => ht (e i) he (hp i)
  omega

/-- A label records the chosen pivots and the two optional requirements
on the endpoints of the upper half. -/
def HighLabel (c : ℕ) (all mid omitLast both : List ℕ) (T : Table n K) : Prop :=
  ∃ x, Contains (orders T) x ∧ x ∈ all ∧
    (LowAt c T → x ∈ mid) ∧ (NoTop T → x ∈ omitLast) ∧
    (LowAt c T → NoTop T → x ∈ both)

variable {bank : List (ℕ × ℕ × ℕ)} {all mid omitLast both : List ℕ}

private def CyclicMinor (s : ℕ) (T : Table n K) : Prop :=
  Detected s T ∨ Detected s (turn T) ∨ Detected s (turn (turn T))

private theorem unturn_minor (h : CyclicMinor s (turn B)) : CyclicMinor s B := by
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl h

private theorem rect_detect {l₁ l₂ l₃ : List ℕ} (h : Splits A B)
    (verified : ∀ {m}, m ∈ bank → MinorCert n s m)
    (hc : RectRowsCover l₁ l₂ l₃ bank)
    (hx : ∃ x ∈ l₁, Contains (orders A) x)
    (hy : ∃ y ∈ l₂, Contains (orders (turn A)) y)
    (hz : ∃ z ∈ l₃, Contains (orders (turn (turn A))) z) : CyclicMinor s B := by
  obtain ⟨m,hb,hu|hu|hu⟩ := rect_row_dispatch hc hx hy hz
  · exact .inl (chain_detect h (verified hb) hu)
  · exact .inr (.inl (chain_detect h.turn (verified hb) hu))
  · exact .inr (.inr (chain_detect h.turn.turn (verified hb) hu))

/-- Four rectangular products of label lists suffice. For two middle
pivots place those modes first and allow each possible omission of the
last pivot. For one middle pivot put it first and require all three omissions. -/
theorem high_detect_of_bank (h₁ : RectRowsCover both mid all bank)
    (h₂ : RectRowsCover mid both all bank) (h₃ : RectRowsCover mid mid omitLast bank)
    (h₄ : RectRowsCover both omitLast omitLast bank)
    (verified : ∀ {m}, m ∈ bank → MinorCert n s m)
    (pick : ∀ {T : Table n K}, (flat T).rank ≤ r → Above (orders T) c →
      HighLabel c all mid omitLast both T) : HighDetect c r s K n := by
  have pair {T W : Table n K} (h : Splits T W)
      (hx : HighLabel c all mid omitLast both T)
      (hy : HighLabel c all mid omitLast both (turn T))
      (hz : HighLabel c all mid omitLast both (turn (turn T)))
      (hx' : LowAt c T) (hy' : LowAt c (turn T))
      (hu : NoTop T ∨ NoTop (turn T) ∨ NoTop (turn (turn T))) : CyclicMinor s W := by
    obtain ⟨x,px,_,mx,_,bx⟩ := hx
    obtain ⟨y,py,_,my,_,by'⟩ := hy
    obtain ⟨z,pz,az,_,oz,_⟩ := hz
    rcases hu with hu|hu|hu
    · exact rect_detect h verified h₁ ⟨x,bx hx' hu,px⟩ ⟨y,my hy',py⟩ ⟨z,az,pz⟩
    · exact rect_detect h verified h₂ ⟨x,mx hx',px⟩ ⟨y,by' hy' hu,py⟩ ⟨z,az,pz⟩
    · exact rect_detect h verified h₃ ⟨x,mx hx',px⟩ ⟨y,my hy',py⟩ ⟨z,oz hu,pz⟩
  have one {T W : Table n K} (h : Splits T W)
      (hx : HighLabel c all mid omitLast both T)
      (hy : HighLabel c all mid omitLast both (turn T))
      (hz : HighLabel c all mid omitLast both (turn (turn T)))
      (hx' : LowAt c T) (hu : NoTop T) (hv : NoTop (turn T)) (hw : NoTop (turn (turn T))) :
      CyclicMinor s W := by
    obtain ⟨x,px,_,_,_,bx⟩ := hx
    obtain ⟨y,py,_,_,oy,_⟩ := hy
    obtain ⟨z,pz,_,_,oz,_⟩ := hz
    exact rect_detect h verified h₄ ⟨x,bx hx' hu,px⟩ ⟨y,oy hv,py⟩ ⟨z,oz hw,pz⟩
  intro A B h hlo ha ha' ha''
  obtain ⟨ax,ay,az,hs⟩ := hlo
  have hx := pick ha ax
  have hy := pick ha' ay
  have hz := pick ha'' az
  rcases hs with ⟨hp,hu⟩|⟨hp,hu,hv,hw⟩
  · rcases hp with ⟨x,y⟩|⟨y,z⟩|⟨z,x⟩
    · exact pair h hx hy hz x y hu
    · apply unturn_minor
      apply pair h.turn hy hz hx y z
      rcases hu with hu|hu|hu
      · exact .inr (.inr hu)
      · exact .inl hu
      · exact .inr (.inl hu)
    · apply unturn_minor
      apply unturn_minor
      apply pair h.turn.turn hz hx hy z x
      rcases hu with hu|hu|hu
      · exact .inr (.inl hu)
      · exact .inr (.inr hu)
      · exact .inl hu
  · rcases hp with x|y|z
    · exact one h hx hy hz x hu hv hw
    · exact unturn_minor (B:=B) (one h.turn hy hz hx y hv hw hu)
    · exact unturn_minor (B:=B) (unturn_minor (B:=turn B) (one h.turn.turn hz hx hy z hw hu hv))

end TongWorld.ArithmeticCuts.TriCut
