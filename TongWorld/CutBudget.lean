import TongWorld.ResidualMinor
import TongWorld.ResidualVolume
import TongWorld.ArithmeticBlocks

/-!
# Rank budgets on a single matrix cut

The budget bounds the real rank of the output on the cut. The correction
is an arbitrary integral matrix times m. Its magnitude and rank are free.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical
noncomputable section

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
    {m R d : ℕ} {ε : ℝ}

def CutFeasible (T : Matrix X Y ℝ) (m R d : ℕ) (ε : ℝ) : Prop :=
  0 < d ∧ ∃ (A G : Matrix X Y ℤ) (Z E : Matrix X Y ℝ),
    Z.rank ≤ R ∧
    (∀ i j, Z i j = (A i j : ℝ) / d) ∧
    (∀ i j, Z i j + (m:ℝ) * G i j + E i j = T i j) ∧
    (∑ i, ∑ j, (E i j)^2) ≤ ε^2 * ∑ i, ∑ j, (T i j)^2

def cutMinimum (T : Matrix X Y ℝ) (m R : ℕ) (ε : ℝ) (restrict : Bool) : ℕ :=
  sInf {d : ℕ | CutFeasible T m R d ε ∧ (restrict = true → Nat.Coprime d m)}

theorem identity_energy (I : Type*) [Fintype I] [DecidableEq I] :
    (∑ i, ∑ j, ((1 : Matrix I I ℝ) i j)^2) = (Fintype.card I : ℝ) := by
  simp [Matrix.one_apply, ite_pow]

theorem identity_tolerance_lower (hm : 2 ≤ m) (he : 0 < ε) (hu : ε ≤ 1)
    (hf : CutFeasible (1 : Matrix I I ℝ) m R d ε) :
    ((Fintype.card I:ℝ) - R) * Real.log ε⁻¹ - R/2 ≤ R * Real.log d := by
  obtain ⟨hd,A,G,Z,E,hz,ha,h,hE⟩ := hf
  rw [identity_energy] at hE
  obtain ⟨s,hs,r,c,hv⟩ := rank_residual_minor hm hd A G Z E ha hz
    (by ext i j; exact h i j)
  exact rank_residual_log_bound hd he hu E hE hs r c hv

/-- Rank times log denominator must pay for the larger scale. -/
theorem identity_cost_lower (hR : R ≤ Fintype.card I) (hm : 2 ≤ m)
    (he : 0 < ε) (hu : ε ≤ 1/3)
    (hf : CutFeasible (1 : Matrix I I ℝ) m R d ε) :
    ((1-ε^2) * Fintype.card I - R) * Real.log (max (m:ℝ) ε⁻¹) -
      Fintype.card I * Real.log 2 ≤ R * Real.log d := by
  have h2 : 1/2 ≤ Real.log 2 := by
    have h0 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h0
    linarith
  rcases le_total ε⁻¹ (m:ℝ) with hm' | he'
  · rw [max_eq_left hm']
    obtain ⟨hd,A,G,Z,E,hz,ha,h,hE⟩ := hf
    have hA : (Int.castRingHom ℝ).mapMatrix A = ((d:ℝ) • (1 : Matrix I I ℝ)) * Z := by
      rw [Matrix.smul_mul, Matrix.one_mul]
      ext i j
      change (A i j : ℝ) = (d:ℝ) * Z i j
      rw [ha, mul_div_cancel₀ _ (by positivity)]
    rw [identity_energy] at hE
    have hr := robust_identity_rank hm hd A G E (fun i j => by rw [← ha]; exact h i j)
      he.le (by linarith) hE
    rw [hA] at hr
    have hd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
    have hm0 : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m from hm))
    have hh := hr.trans (Nat.cast_le.mpr ((Matrix.rank_mul_le_right _ _).trans hz))
    rw [div_le_iff₀ (by positivity : 0 < Real.log m + Real.log d)] at hh
    have hs : 0 < 1 - ε^2 := by nlinarith
    have ht : ε ≤ Real.sqrt (1 - ε^2) := (Real.le_sqrt he.le hs.le).mpr (by nlinarith)
    have hl : Real.log (1 + ε / Real.sqrt (1 - ε^2)) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith [div_le_one_of_le₀ ht (Real.sqrt_nonneg _)])
    have hc := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (1-ε^2) * (Fintype.card I:ℝ))
    have hpos : 0 ≤ Real.log 2 := by linarith
    have hcost : 0 ≤ ε^2 * Fintype.card I * Real.log 2 := by positivity
    linarith only [hh,hc,hcost]
  · rw [max_eq_right he']
    have hr := identity_tolerance_lower hm he (by linarith) hf
    have hl := Real.log_nonneg ((one_le_inv₀ he).mpr (by linarith))
    have hh : 0 ≤ ε^2 * Fintype.card I * Real.log ε⁻¹ := by positivity
    have ht := mul_le_mul (Nat.cast_le.mpr hR) h2 (by norm_num) (Nat.cast_nonneg _)
    linarith only [hr,hh,ht]

end
end TongWorld.ArithmeticCuts
