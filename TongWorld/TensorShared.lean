import TongWorld.TensorAsymptotics

/-!
# Shared-index tensors with a common separating cut

A site stores one copy of every label incident to it. If each support
meets both sides of a cut, either side recovers the entire global label.
The resulting tensor admits the same leading denominator cost under a CP
rank bound and under simultaneous rank bounds on every cut.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open Filter Topology
open scoped Classical

variable {V J : Type*} (S : J → Finset V) (d : J → ℕ) (C : Finset V)

/-- Local data at one vertex of the support hypergraph. -/
abbrev SiteAlphabet (S : J → Finset V) (d : J → ℕ) (v : V) :=
  ∀ j : {j // v ∈ S j}, Fin (d j.val)

/-- Every occurrence of j carries one common label. -/
def CopiesAgree (x : Entries (SiteAlphabet S d)) (j : J) : Prop :=
  ∃ z : Fin (d j), ∀ v (hv : v ∈ S j), x v ⟨j,hv⟩ = z

variable (hsplit : ∀ j, meetsLeft S C j ∧ meetsRight S C j)

include hsplit in
theorem copies_agree_iff (x : Entries (SiteAlphabet S d)) (j : J) :
    CopiesAgree S d x j ↔ ∀ v w (hv : v ∈ S j) (hw : w ∈ S j),
      x v ⟨j,hv⟩ = x w ⟨j,hw⟩ := by
  constructor
  · rintro ⟨z,hz⟩ v w hv hw
    exact (hz v hv).trans (hz w hw).symm
  · intro h
    obtain ⟨v,hv,_⟩ := (hsplit j).1
    exact ⟨x v ⟨j,hv⟩, fun w hw => h w v hw hv⟩

/-- Replicate each global label at all sites in its support. -/
def sharedTensorEmbedding (hsplit : ∀ j, meetsLeft S C j ∧ meetsRight S C j) :
    (∀ j, Fin (d j)) ↪ Entries (SiteAlphabet S d) where
  toFun i v j := i j.val
  inj' := by
    intro i k h
    funext j
    obtain ⟨v,hv,_⟩ := (hsplit j).1
    exact congrFun (congrFun h v) ⟨j,hv⟩

theorem shared_tensor_mem_range (x : Entries (SiteAlphabet S d)) :
    x ∈ Set.range (sharedTensorEmbedding S d C hsplit) ↔ ∀ j, CopiesAgree S d x j := by
  constructor
  · rintro ⟨i,rfl⟩ j
    exact ⟨i j, fun _ _ => rfl⟩
  · intro h
    unfold CopiesAgree at h
    choose i hi using h
    refine ⟨i,?_⟩
    funext v j
    exact (hi j.val v j.property).symm

theorem shared_tensor_separates :
    Separates (sharedTensorEmbedding S d C hsplit) (fun v => v ∈ C) := by
  constructor
  · intro i k h
    funext j
    obtain ⟨v,hv,hc⟩ := (hsplit j).1
    exact congrFun (congrFun h ⟨v,hc⟩) ⟨j,hv⟩
  · intro i k h
    funext j
    obtain ⟨v,hv,hc⟩ := (hsplit j).2
    exact congrFun (congrFun h ⟨v,hc⟩) ⟨j,hv⟩

variable [Fintype J]

/-- The tensor of agreement indicators, defined independently of a cut. -/
def sharedTensor (x : Entries (SiteAlphabet S d)) : ℝ :=
  ∏ j, if CopiesAgree S d x j then (1 : ℝ) else 0

theorem shared_tensor_eq_support :
    sharedTensor S d = supportTensor (sharedTensorEmbedding S d C hsplit) := by
  funext x
  rw [sharedTensor, supportTensor]
  by_cases h : ∀ j, CopiesAgree S d x j
  · rw [if_pos ((shared_tensor_mem_range S d C hsplit x).mpr h)]
    exact Finset.prod_eq_one fun j _ => if_pos (h j)
  · rw [if_neg (mt (shared_tensor_mem_range S d C hsplit x).mp h)]
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- Regrouping the vertex coordinates by index gives the original
shared-index matrix, including all inconsistent rows and columns. -/
theorem tabulate_shared_tensor (x : Side (SiteAlphabet S d) (fun v => v ∈ C))
    (y : Side (SiteAlphabet S d) (fun v => v ∉ C)) :
    tabulate (fun v => v ∈ C) (sharedTensor S d) x y =
      sharedIndexCut S d C (fun j v => x ⟨v.val,v.property.2⟩ ⟨j,v.property.1⟩)
        (fun j v => y ⟨v.val,v.property.2⟩ ⟨j,v.property.1⟩) := by
  rw [tabulate, Matrix.of_apply, sharedTensor, sharedIndexCut, Matrix.of_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,fun v => ?_,fun v => ?_⟩
    · simpa [v.property.2] using hz v.val v.property.1
    · simpa [v.property.2] using hz v.val v.property.1
  · rintro ⟨z,hx,hy⟩
    refine ⟨z,fun v hv => ?_⟩
    by_cases hc : v ∈ C
    · simpa [hc] using hx ⟨v,hv,hc⟩
    · simpa [hc] using hy ⟨v,hv,hc⟩

theorem shared_labels_card :
    Fintype.card (∀ j, Fin (d j)) = ∏ j, d j := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]

variable [Fintype V] {s R m : ℕ} (hn : (∏ j, d j) = s + R)
    (hs : 0 < s) (hr : 0 < R) (hm : 2 ≤ m)

include hsplit in
theorem shared_tensor_energy :
    (∑ x, sharedTensor S d x ^ 2) = ((∏ j, d j : ℕ) : ℝ) := by
  rw [shared_tensor_eq_support S d C hsplit, support_energy, shared_labels_card]

include hsplit hn hs hr hm

/-- Finite denominator bounds hold for each of the two global budgets. -/
theorem shared_tensor_sharp_sandwich {ε : ℝ} (he : 0 < ε) (hx : 1 ≤ cutScale s R ε)
    (restrict : Bool) :
    let bound := fun P : (Entries (SiteAlphabet S d) → ℝ) → Prop =>
      let D := tensorMinimum (sharedTensor S d) P m ε restrict
      (TensorFeasible (sharedTensor S d) P m D ε ∧ (restrict = true → Nat.Coprime D m)) ∧
        cutScale s R ε ^ s ≤ (D:ℝ) ∧ (D:ℝ) ≤ (cutScale s R ε + factorSpacing s m)^s
    bound (CPBound R) ∧ bound (EveryCut R) := by
  rw [shared_tensor_eq_support S d C hsplit]
  have hsep := shared_tensor_separates S d C hsplit
  have hcard := (shared_labels_card d).trans hn
  exact ⟨tensor_sharp_sandwich _ _ hsep _ (fun _ h => h)
      (fun _ h => cp_every_cut h _) hcard hs hr hm he hx restrict,
    tensor_sharp_sandwich _ _ hsep _ (fun _ h => cp_every_cut h)
      (fun _ h => h _) hcard hs hr hm he hx restrict⟩

/-- The number of global labels is the product of all dimensions. -/
theorem shared_tensor_cp_and_joint_limit (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < ε n) (restrict : Bool) :
    let law := fun P : (Entries (SiteAlphabet S d) → ℝ) → Prop =>
      Tendsto (fun n => (tensorMinimum (sharedTensor S d) P m (ε n) restrict:ℝ) /
        (Real.sqrt ((s:ℝ)/(s+R:ℝ)) / ε n) ^ (max 1 ((s:ℝ)/R))) atTop (𝓝 1)
    law (CPBound R) ∧ law (EveryCut R) := by
  rw [shared_tensor_eq_support S d C hsplit]
  exact cp_and_joint_limit _ _ (shared_tensor_separates S d C hsplit)
    ((shared_labels_card d).trans hn) hs hr hm ε he hpos restrict

end TongWorld.ArithmeticCuts
end
