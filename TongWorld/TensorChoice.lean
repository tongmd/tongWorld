import TongWorld.SingleRounding
import TongWorld.RoundNeighbors
import TongWorld.TensorRounding

/-! # The two possible common denominators on any separating support

Between the single matrix bound and the signed tensor lift there is at
most one integer step once the one-cut rounding theorem applies.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    {s R m : ℕ} {ε : ℝ}
    (e : I ↪ Entries A) (C : V → Prop) (hc : Separates e C)
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m)
    (P : (Entries A → ℝ) → Prop)
    (hp : ∀ Z, CPBound R Z → P Z) (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R)
    (he : 0 < ε)

include hc hn hs hr hm hp hz he

theorem tensor_budget_bounds (restrict : Bool) :
    let D := tensorMinimum (supportTensor e) P m ε restrict
    (TensorFeasible (supportTensor e) P m D ε ∧ (restrict = true → Nat.Coprime D m)) ∧
    identityMinimum (s+R) m R ε restrict ≤ D ∧
    D ≤ roundedBudget m s (s+R) ε false := by
  let S := {d : ℕ | TensorFeasible (supportTensor e) P m d ε ∧
    (restrict = true → Nat.Coprime d m)}
  let b := roundedBudget m s (s+R) ε false
  have hb : b ∈ S := by
    obtain ⟨hd,hE,hw⟩ := roundedBudget_spec hm hs (show 0 < s+R by omega) he false
    have hsign : (m:ℤ) ∣ (b:ℤ)-1 ∨ (m:ℤ) ∣ (b:ℤ)+1 := by simpa [b] using hw
    obtain ⟨hd',B,G,Z,E,hZ,ha,h,herr⟩ :=
      support_signed_upper e hn hs hr hm hd hsign (by rwa [hn])
    exact ⟨⟨hd',B,G,Z,E,hp Z hZ,ha,h,herr⟩,fun _ => signed_coprime hsign⟩
  have hf := Nat.sInf_mem (show S.Nonempty from ⟨b,hb⟩)
  refine ⟨hf,?_,Nat.sInf_le hb⟩
  unfold identityMinimum cutMinimum
  apply Nat.sInf_le
  exact ⟨tensor_identity_lower e C hc P hz hn hs hf.1,hf.2⟩

/-- At high precision, the coprime minimum has no remaining dependence on
the support or on which other cuts have rank constraints. -/
theorem tensor_uniform_coprime
    (hu : (3*(m:ℝ)-2) / Real.sqrt 2 < Real.sqrt ((s:ℝ)/(s+R:ℕ)) / ε) :
    tensorMinimum (supportTensor e) P m ε true = roundedBudget m s (s+R) ε false := by
  obtain ⟨_,lo,hi⟩ := tensor_budget_bounds e C hc hn hs hr hm P hp hz he true
  rw [identity_uniform_rounding hs hr hm he hu true] at lo
  exact le_antisymm hi lo

/-- Without a coprimality constraint there are at most two possibilities.
The smaller value can differ only when it is divisible by m. -/
theorem tensor_uniform_choice
    (hu : (3*(m:ℝ)-2) / Real.sqrt 2 < Real.sqrt ((s:ℝ)/(s+R:ℕ)) / ε) :
    let D := tensorMinimum (supportTensor e) P m ε false
    let a := roundedBudget m s (s+R) ε true
    let b := roundedBudget m s (s+R) ε false
    D = b ∨ (D = a ∧ m ∣ a ∧ b = a+1) := by
  obtain ⟨_,lo,hi⟩ := tensor_budget_bounds e C hc hn hs hr hm P hp hz he false
  rw [identity_uniform_rounding hs hr hm he hu false] at lo
  obtain ⟨_,hne,heq⟩ := rounded_neighbors hm hs (show 0 < s+R by omega) he
  change roundedBudget m s (s+R) ε true ≤ tensorMinimum (supportTensor e) P m ε false at lo
  dsimp only
  rcases hi.eq_or_lt with h|h
  · exact Or.inl h
  exact Or.inr ⟨by omega,heq.mp (lo.trans_lt h),by omega⟩

/-- If the zero class makes a difference, there is just one feasibility
test left, at the single-matrix optimum. -/
theorem tensor_zero_criterion
    (hu : (3*(m:ℝ)-2) / Real.sqrt 2 < Real.sqrt ((s:ℝ)/(s+R:ℕ)) / ε)
    (hdiv : m ∣ roundedBudget m s (s+R) ε true) :
    let a := roundedBudget m s (s+R) ε true
    tensorMinimum (supportTensor e) P m ε false = a+1 ↔
      ¬ TensorFeasible (supportTensor e) P m a ε := by
  let a := roundedBudget m s (s+R) ε true
  let D := tensorMinimum (supportTensor e) P m ε false
  constructor
  · intro hD hf
    have hle : D ≤ a := by
      unfold D tensorMinimum
      apply Nat.sInf_le
      exact ⟨hf,fun h => by contradiction⟩
    change D = a+1 at hD
    rw [hD] at hle
    exact Nat.not_succ_le_self a hle
  intro hno
  have hd : D ≠ a := by
    intro hda
    have hf : TensorFeasible (supportTensor e) P m D ε :=
      (tensor_budget_bounds e C hc hn hs hr hm P hp hz he false).1.1
    rw [hda] at hf
    exact hno hf
  have hchoice := tensor_uniform_choice e C hc hn hs hr hm P hp hz he hu
  have heq := (rounded_neighbors hm hs (show 0 < s+R by omega) he).2
  have hlt := heq.2.mpr hdiv
  have hmax := heq.1
  dsimp only [D,a] at hd
  dsimp only at hchoice ⊢
  omega

end TongWorld.ArithmeticCuts
end
