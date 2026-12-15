import TongWorld.CutLift
import TongWorld.CutFactors
import TongWorld.CutSlots
import TongWorld.CutCRT
import TongWorld.CutPrecision

/-! # A coprime denominator with additive spacing on each factor

For s = N − R take q = min R s. Each of the first s coordinates
omits q consecutive factors from its error numerator. The remaining R
coordinates are exact and realize the prescribed diagonal modulo m.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical
noncomputable section

variable {s m R t : ℕ} {x ε : ℝ}

def factorSpacing (s m : ℕ) : ℕ := 1 + (1+s)*(m*s.factorial)

theorem cut_factor_witness (hr : 0 < R) (hs : 0 < s) (hm : 2 ≤ m)
    (hx : 1 ≤ x) (he : (x^(min R s))^2 * ε^2 * ((s:ℝ)+R) = s)
    (ht : x ≤ (t:ℝ)) (b : Fin s → ℕ) (hb : ∀ j, t ≤ b j)
    (hmod : ∀ j, b j ≡ 1 [MOD m]) (hc : ∀ j, Nat.Coprime m (b j))
    (hp : Pairwise (fun i j => Nat.Coprime (b i) (b j))) :
    CutFeasible (1 : Matrix (Fin (s+R)) (Fin (s+R)) ℝ) m R (∏ j, b j) ε := by
  letI : NeZero s := ⟨hs.ne'⟩
  have ht0 : 0 < t := by exact_mod_cast (lt_of_lt_of_le (by linarith : (0:ℝ) < x) ht)
  let d := ∏ j, b j
  have hd : 0 < d := Finset.prod_pos (fun j _ => ht0.trans_le (hb j))
  obtain ⟨w,hw,hj⟩ := cut_slots (lt_min hr hs) (min_le_right R s) ht0 b hb hmod
  let v : Fin s ⊕ Fin R → ℕ := Sum.elim w (fun _ => 0)
  obtain ⟨hv,hsupp⟩ := cut_slots_diagonal (min_le_left R s) b w hw hj
  let B : Option (Fin s) → ℕ := fun j => j.elim m b
  have hB : ∀ j, 0 < B j := by
    rintro (_|j)
    · exact lt_of_lt_of_le (by decide : 0 < 2) hm
    · exact ht0.trans_le (hb j)
  obtain ⟨A,ha,hdvd⟩ := cut_crt B hB (cut_adjoin_modulus b hc hp) (fun i => d - v i) hsupp
  have hprod : ∏ j, B j = m*d := by rw [Fintype.prod_option]; rfl
  rw [hprod] at hdvd
  refine (identity_feasible_fin (I := Fin s ⊕ Fin R) (by simp : Fintype.card (Fin s ⊕ Fin R) =
    s+R)).mp (cut_of_diagonal_lift hd v (fun i => (hv i).1) ?_ A ha hdvd)
  exact cut_residual_energy hx hd he w (fun i => (hw i).1) ht

/-- A single denominator works for either coprimality convention. -/
theorem cut_sharp_upper (hr : 0 < R) (hs : 0 < s) (hm : 2 ≤ m)
    (hx : 1 ≤ x) (he : (x^(min R s))^2 * ε^2 * ((s:ℝ)+R) = s)
    (restrict : Bool) :
    let D := identityMinimum (s+R) m R ε restrict
    (CutFeasible (1 : Matrix (Fin (s+R)) (Fin (s+R)) ℝ) m R D ε ∧
      (restrict = true → Nat.Coprime D m)) ∧ (D:ℝ) ≤ (x + factorSpacing s m)^s := by
  let t := ⌈x⌉₊
  have ht : x ≤ (t:ℝ) := Nat.le_ceil x
  have ht0 : 0 < t := Nat.ceil_pos.mpr (by linarith)
  obtain ⟨b,hb,hp⟩ := cut_factors_add s m t hm ht0
  have hf := cut_factor_witness hr hs hm hx he ht b (fun i => (hb i).1)
    (fun i => (hb i).2.2.2.1) (fun i => (hb i).2.2.2.2) hp
  let S : Set ℕ := {k | CutFeasible (1 : Matrix (Fin (s+R)) (Fin (s+R)) ℝ) m R k ε ∧
    (restrict = true → Nat.Coprime k m)}
  have hmem : ∏ i, b i ∈ S :=
    ⟨hf,fun _ => Nat.coprime_fintype_prod_left_iff.mpr fun i => (hb i).2.2.2.2.symm⟩
  refine ⟨Nat.sInf_mem ⟨_,hmem⟩,(Nat.cast_le (α := ℝ) |>.mpr (Nat.sInf_le hmem)).trans ?_⟩
  rw [Nat.cast_prod]
  have hle (i : Fin s) : (b i:ℝ) ≤ x + factorSpacing s m := by
    have hi := Nat.cast_le (α := ℝ) |>.mpr (hb i).2.1
    have ht1 : (t:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith)
    unfold factorSpacing
    push_cast at hi ⊢
    linarith only [hi,ht1]
  calc
    _ ≤ ∏ _ : Fin s, (x + (factorSpacing s m:ℝ)) :=
      Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hle i)
    _ = _ := by simp

end
end TongWorld.ArithmeticCuts
