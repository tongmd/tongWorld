import TongWorld.RecordMerge

/-! # The abelian group law on exactly mergeable endpoints -/

namespace TongWorld.RecordMerge

variable {G X : Type*} [Group G] [MulAction G X] (o : X) (D : X → X → X)
    (htrans : Function.Surjective (fun g : G => g • o)) (h : Exact G o D)

include htrans h in
/-- Each operation acts on endpoints by a translation for the merge law. -/
theorem record_action (g : G) (x : X) : D (g • o) x = g • x := by
  obtain ⟨k,rfl⟩ := htrans x
  exact (h g k).1.trans (mul_smul g k o)

/-- A transitive action with an exact decoder induces an abelian group
on the endpoints. Only the inverse uses a choice of representative. -/
noncomputable def recordGroup : AddCommGroup X where
  add := D
  zero := o
  neg x := (htrans x).choose⁻¹ • o
  nsmul := @nsmulRec X ⟨o⟩ ⟨D⟩
  zsmul := @zsmulRec X ⟨o⟩ ⟨D⟩ ⟨fun x => (htrans x).choose⁻¹ • o⟩ (@nsmulRec X ⟨o⟩ ⟨D⟩)
  zero_add x := by
    simpa only [one_smul] using record_action o D htrans h 1 x
  add_zero x := by
    obtain ⟨g,rfl⟩ := htrans x
    exact record_action o D htrans h g o
  neg_add_cancel x := by
    change D ((htrans x).choose⁻¹ • o) x = o
    rw [record_action o D htrans h]
    exact (congrArg (fun y => (htrans x).choose⁻¹ • y) (htrans x).choose_spec.symm).trans
      (inv_smul_smul _ _)
  add_comm x y := by
    obtain ⟨g,rfl⟩ := htrans x
    obtain ⟨k,rfl⟩ := htrans y
    exact (h g k).1.trans (h k g).2.symm
  add_assoc x y z := by
    obtain ⟨g,rfl⟩ := htrans x
    obtain ⟨k,rfl⟩ := htrans y
    change D (D (g • o) (k • o)) z = D (g • o) (D (k • o) z)
    rw [(h g k).1, record_action o D htrans h, record_action o D htrans h,
      record_action o D htrans h, mul_smul]

theorem record_add (x y : X) :
    letI := recordGroup o D htrans h
    x + y = D x y := rfl

theorem record_zero :
    letI := recordGroup o D htrans h
    (0 : X) = o := rfl

end TongWorld.RecordMerge
