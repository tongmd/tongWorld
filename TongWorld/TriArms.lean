import TongWorld.TriCut
import Mathlib.Data.Fin.VecNotation

/-! # Triangular lists of lengths six and seven for the eighth coefficient -/

namespace TongWorld.ArithmeticCuts.TriCut

private def armA : Arm 8 6 :=
  ![((0,4),(1,0)),((2,4),(1,1)),((0,3),(2,0)),((0,2),(1,2)),
    ((0,1),(1,3)),((0,0),(1,4))]

private def armTwo (b x : Fin 8) : Arm 8 7 :=
  if x = 4 then
    ![((0,5),(1,0)),((0,4),(1,1)),((0,3),(1,2)),((2,4),(1,3)),
      ((0,2),(2,1)),((0,1),(1,4)),((0,0),(1,5))]
  else
    ![((0,5),(1,0)),((0,4),(1,1)),((2,5),(1,2)),((0,3),(2,4-b)),
      ((0,2),(1,3)),((0,1),(1,4)),((0,0),(1,5))]

private def armThree (x : Fin 8) : Arm 8 7 :=
  if x = 5 then
    ![((0,4),(1,0)),((0,3),(1,1)),((2,5),(1,2)),((0,2),(2,1)),
      ((2,4),(1,3)),((0,1),(2,2)),((0,0),(1,4))]
  else if x = 6 then
    ![((0,4),(1,0)),((0,3),(1,1)),((1,6),(2,1)),((0,2),(1,2)),
      ((2,4),(1,3)),((0,1),(2,2)),((0,0),(1,4))]
  else
    ![((0,4),(1,0)),((1,7),(2,0)),((0,3),(1,1)),((0,2),(1,2)),
      ((2,4),(1,3)),((0,1),(2,2)),((0,0),(1,4))]

/-- A minor common to every tensor matching the indicated slices. -/
def Witness (m : ℕ) (X Y Z : Fin 8 → Prop) : Prop :=
  ∃ (s : Fin 3 → Fin 8) (u v : Arm 8 m), Fits s X Y u ∧ Fits s X Z v ∧ Apart s X Y u v

variable {m : ℕ} {X Y Z X' Y' Z' : Fin 8 → Prop}

private theorem fits_mono {s : Fin 3 → Fin 8} {u : Arm 8 m}
    (h : Fits s X Y u) (hx : ∀ i, X i → X' i) (hy : ∀ i, Y i → Y' i) : Fits s X' Y' u := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨he,hv,hw⟩ := h.1 i
    exact ⟨he,hv.imp (hx _) (hy _),hw⟩
  · exact (h.2 i j hij).imp_right fun ⟨hv,hw⟩ => ⟨hv.imp (hx _) (hy _),hw⟩

theorem Witness.mono (h : Witness m X Y Z) (hx : ∀ i, X i → X' i)
    (hy : ∀ i, Y i → Y' i) (hz : ∀ i, Z i → Z' i) : Witness m X' Y' Z' := by
  obtain ⟨s,u,v,h₁,h₂,h₃⟩ := h
  refine ⟨s,u,v,fits_mono h₁ hx hy,fits_mono h₂ hx hz,fun i j => ?_⟩
  exact (h₃ i j).imp_right fun ⟨hv,hw⟩ => ⟨hv.imp (hx _) (hy _),hw⟩

theorem arm_a (hx : X 3 ∧ X 4) (hy : Y 4) (hz : Z 4) : Witness 6 X Y Z := by
  have h : Witness 6 (fun i => i=3 ∨ i=4) (fun i => i=4) (fun i => i=4) := by
    refine ⟨![2,3,4],armA,armA,?_⟩
    unfold Fits Apart sees
    decide
  apply h.mono
  · rintro i (rfl|rfl) <;> tauto
  · rintro i rfl; exact hy
  · rintro i rfl; exact hz

private theorem fits_two : ∀ b x : Fin 8,
    ((b = 4 ∧ (x = 4 ∨ x = 5)) ∨ (b = 3 ∧ x = 5)) →
    Fits ![0,2,b] (fun i => i=2 ∨ i=b) (fun i => i=x) (armTwo b x) := by
  unfold Fits sees
  decide

private theorem apart_two : ∀ b x y : Fin 8,
    ((b = 4 ∧ (x = 4 ∨ x = 5) ∧ (y = 4 ∨ y = 5)) ∨ (b = 3 ∧ x = 5 ∧ y = 5)) →
    Apart ![0,2,b] (fun i => i=2 ∨ i=b) (fun i => i=x) (armTwo b x) (armTwo b y) := by
  unfold Apart sees
  decide

theorem arm_two {b x y : Fin 8}
    (h : (b = 4 ∧ (x = 4 ∨ x = 5) ∧ (y = 4 ∨ y = 5)) ∨ (b = 3 ∧ x = 5 ∧ y = 5))
    (hx : X 2 ∧ X b) (hy : Y x) (hz : Z y) : Witness 7 X Y Z := by
  have hw : Witness 7 (fun i => i=2 ∨ i=b) (fun i => i=x) (fun i => i=y) :=
    ⟨_,_,_,fits_two b x (by tauto),fits_two b y (by tauto),apart_two b x y h⟩
  apply hw.mono
  · rintro i (rfl|rfl) <;> tauto
  · rintro i rfl; exact hy
  · rintro i rfl; exact hz

private theorem fits_three : ∀ x : Fin 8, 5 ≤ x.val →
    Fits ![0,3,4] (fun i => i=3 ∨ i=4) (fun i => i=4 ∨ i=x) (armThree x) := by
  unfold Fits sees
  decide

private theorem apart_three : ∀ x y : Fin 8, 5 ≤ x.val → 5 ≤ y.val →
    Apart ![0,3,4] (fun i => i=3 ∨ i=4) (fun i => i=4 ∨ i=x) (armThree x) (armThree y) := by
  unfold Apart sees
  decide

theorem arm_three {x y : Fin 8} (h : 5 ≤ x.val) (h' : 5 ≤ y.val)
    (hx : X 3 ∧ X 4) (hy : Y 4 ∧ Y x) (hz : Z 4 ∧ Z y) : Witness 7 X Y Z := by
  have hw : Witness 7 (fun i => i=3 ∨ i=4) (fun i => i=4 ∨ i=x) (fun i => i=4 ∨ i=y) :=
    ⟨_,_,_,fits_three x h,fits_three y h',apart_three x y h h'⟩
  apply hw.mono <;> rintro i (rfl|rfl) <;> tauto

end TongWorld.ArithmeticCuts.TriCut
