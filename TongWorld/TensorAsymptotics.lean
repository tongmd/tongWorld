import TongWorld.TensorUpper
import TongWorld.CutAsymptotics

/-! # Exact high-precision cost for a common tensor approximation

Consider any constraint that admits every output of CP rank at most R
and forces rank at most R on one separating cut. Its leading denominator
cost is the same as for the identity matrix of the support size.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open Filter Topology
open scoped Classical

variable {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    {s R m d : ℕ} {ε : ℝ}
    (e : I ↪ Entries A) (C : V → Prop) (hsep : Separates e C)
    (P : (Entries A → ℝ) → Prop)
    (hp : ∀ Z, CPBound R Z → P Z) (hc : ∀ Z, P Z → (tabulate C Z).rank ≤ R)
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : 0 < R) (hm : 2 ≤ m)

include hsep hc hn hs in
theorem tensor_identity_lower (hf : TensorFeasible (supportTensor e) P m d ε) :
    CutFeasible (1 : Matrix (Fin (s+R)) (Fin (s+R)) ℝ) m R d ε := by
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hd,B,G,Z,E,hP,ha,h,hE⟩ := hf
  exact (identity_feasible_fin hn).mp ((separating_cut_identity e C hsep).mp
    (tensor_on_cut C B G hd (hc Z hP) ha h hE))

include hsep hp hc hn hs hr hm

theorem tensor_sharp_sandwich (he : 0 < ε) (hx : 1 ≤ cutScale s R ε) (restrict : Bool) :
    let D := tensorMinimum (supportTensor e) P m ε restrict
    (TensorFeasible (supportTensor e) P m D ε ∧ (restrict = true → Nat.Coprime D m)) ∧
      cutScale s R ε ^ s ≤ (D:ℝ) ∧ (D:ℝ) ≤ (cutScale s R ε + factorSpacing s m)^s := by
  obtain ⟨k,⟨hk,B,G,Z,E,hz,ha,h,hE⟩,hco,hu⟩ := support_cp_upper e hn hs hr hm he hx
  let S := {d | TensorFeasible (supportTensor e) P m d ε ∧ (restrict = true → Nat.Coprime d m)}
  have hw : k ∈ S := ⟨⟨hk,B,G,Z,E,hp Z hz,ha,h,hE⟩,fun _ => hco⟩
  have hf : sInf S ∈ S := Nat.sInf_mem ⟨k,hw⟩
  exact ⟨hf,cut_sharp_lower hs hr hm hx (cutScale_spec hs hr he)
    (tensor_identity_lower e C hsep P hc hn hs hf.1), (Nat.cast_le.mpr (Nat.sInf_le hw)).trans hu⟩

theorem tensor_denominator_limit (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < ε n) (restrict : Bool) :
    Tendsto (fun n => (tensorMinimum (supportTensor e) P m (ε n) restrict:ℝ) /
      (Real.sqrt ((s:ℝ)/(s+R:ℝ)) / ε n) ^ (max 1 ((s:ℝ)/R))) atTop (𝓝 1) := by
  have hx := cutScale_tendsto hs hr ε he hpos
  have hh := (tendsto_const_nhds (x := (1:ℝ)) |>.add
    (hx.const_div_atTop (factorSpacing s m:ℝ))).pow s
  simp only [add_zero,one_pow] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hpos,hx.eventually (eventually_ge_atTop 1)] with n h h1
    rw [← cutScale_pow hs hr h]
    exact (one_le_div (pow_pos (zero_lt_one.trans_le h1) _)).mpr
      (tensor_sharp_sandwich e C hsep P hp hc hn hs hr hm h h1 restrict).2.1
  · filter_upwards [hpos,hx.eventually (eventually_ge_atTop 1)] with n h h1
    rw [← cutScale_pow hs hr h]
    have h0 := zero_lt_one.trans_le h1
    refine (div_le_div_of_nonneg_right
      (tensor_sharp_sandwich e C hsep P hp hc hn hs hr hm h h1 restrict).2.2
      (pow_nonneg h0.le _)).trans_eq ?_
    rw [← div_pow,add_div,div_self h0.ne']

omit hp hc in
theorem cp_and_joint_limit (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < ε n) (restrict : Bool) :
    let law := fun Q : (Entries A → ℝ) → Prop =>
      Tendsto (fun n => (tensorMinimum (supportTensor e) Q m (ε n) restrict:ℝ) /
        (Real.sqrt ((s:ℝ)/(s+R:ℝ)) / ε n) ^ (max 1 ((s:ℝ)/R))) atTop (𝓝 1)
    law (CPBound R) ∧ law (EveryCut R) := by
  refine ⟨tensor_denominator_limit e C hsep _ (fun _ h => h)
      (fun _ h => cp_every_cut h C) hn hs hr hm ε he hpos restrict,
    tensor_denominator_limit e C hsep _ (fun _ h => cp_every_cut h)
      (fun _ h => h C) hn hs hr hm ε he hpos restrict⟩

end TongWorld.ArithmeticCuts
end
