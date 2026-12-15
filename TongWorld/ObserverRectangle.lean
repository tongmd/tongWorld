import TongWorld.ObserverRectangleSets
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximation of bounded losses by finite rectangular tables

Quantize the whole vector of losses at once. Outside an exceptional set
the finite row and column labels recover its quantized value. Integrating
the approximation error controls every finite readout simultaneously.
-/

open MeasureTheory
open scoped Classical
noncomputable section
namespace TongWorld.ObserverExtension

variable {Ω D : Type*} [MeasurableSpace Ω] [Fintype D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → Ω → D → ℝ)
    (hm : ∀ d, Measurable (fun p : Ω × Ω => L p.1 p.2 d))
    (hb : ∀ x y d, 0 ≤ L x y d ∧ L x y d ≤ 1)

include hm hb

private theorem grid_outside_small_set {η : ℝ} (hη : 0 < η) :
    ∃ (m n : ℕ) (f : Ω → Fin m) (g : Ω → Fin n) (P : Fin m → Fin n → D → ℝ)
      (S : Set (Ω × Ω)), Measurable f ∧ Measurable g ∧ MeasurableSet S ∧
      (μ.prod μ).real S < η ∧ (∀ i j d, 0 ≤ P i j d ∧ P i j d ≤ 1) ∧
      ∀ p : Ω × Ω, p ∉ S → ∀ d, |L p.1 p.2 d - P (f p.1) (g p.2) d| ≤ η := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hη
  let N := k + 1
  have hN : (0 : ℝ) < N := by unfold N; positivity
  have hN' : 1 / (N : ℝ) < η := by simpa [N] using hk
  let Q (p : Ω × Ω) (d : D) : Fin (N+1) :=
    ⟨⌊L p.1 p.2 d * (N : ℝ)⌋₊, Nat.lt_succ_of_le
      (Nat.floor_le_of_le (mul_le_of_le_one_left hN.le (hb _ _ _).2))⟩
  have hQ (v : D → Fin (N+1)) : MeasurableSet {p | Q p = v} := by
    have he : {p | Q p = v} =
        ⋂ d, {p : Ω × Ω | ⌊L p.1 p.2 d * (N : ℝ)⌋₊ = (v d).val} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      exact ⟨fun h d => congrArg Fin.val (congrFun h d), fun h => funext fun d => Fin.ext (h d)⟩
    rw [he]
    exact MeasurableSet.iInter fun d =>
      ((hm d).mul_const (N : ℝ)).nat_floor (measurableSet_singleton _)
  obtain ⟨m,n,f,g,T,S,hf,hg,hs,hsmall,hT⟩ := rectangle_finite (μ.prod μ) Q hQ hη
  let P (i : Fin m) (j : Fin n) (d : D) := ((T i j d).val : ℝ) / (N : ℝ)
  refine ⟨m,n,f,g,P,S,hf,hg,hs,hsmall,?_,?_⟩
  · intro i j d
    unfold P
    refine ⟨by positivity, (div_le_one hN).mpr ?_⟩
    exact_mod_cast Nat.le_of_lt_succ (T i j d).isLt
  · intro p hp d
    unfold P
    rw [hT p hp]
    let x := L p.1 p.2 d
    change |x - (⌊x * (N : ℝ)⌋₊ : ℝ) / N| ≤ η
    have hx : 0 ≤ x := (hb _ _ d).1
    have hlo : (⌊x * (N : ℝ)⌋₊ : ℝ) / N ≤ x :=
      (div_le_iff₀ hN).mpr (Nat.floor_le (mul_nonneg hx hN.le))
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    refine le_trans ?_ hN'.le
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN, add_comm]
    exact (Nat.lt_floor_add_one _).le

theorem rectangle_error_integrable {m n : ℕ} (f : Ω → Fin m) (g : Ω → Fin n)
    (P : Fin m → Fin n → D → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hp : ∀ i j d, 0 ≤ P i j d ∧ P i j d ≤ 1) :
    Integrable (fun p : Ω × Ω => ∑ d, |L p.1 p.2 d - P (f p.1) (g p.2) d|) (μ.prod μ) := by
  refine integrable_finset_sum _ fun d _ => ?_
  have hmP : Measurable (fun p : Ω × Ω => P (f p.1) (g p.2) d) :=
    (measurable_of_finite (fun ij : Fin m × Fin n => P ij.1 ij.2 d)).comp
      ((hf.comp measurable_fst).prodMk (hg.comp measurable_snd))
  refine (integrable_const (1 : ℝ)).mono' (continuous_abs.measurable.comp ((hm d).sub hmP)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  simp only [Real.norm_eq_abs, abs_abs]
  have h1 := hb p.1 p.2 d
  have h2 := hp (f p.1) (g p.2) d
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Finite row and column labels approximate the full loss vector in L¹.
No topology, countable generation or atomlessness is required on Ω. -/
theorem rectangle_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      ∃ (f : Ω → Fin m) (g : Ω → Fin n) (P : Fin m → Fin n → D → ℝ),
      Measurable f ∧ Measurable g ∧ (∀ i j d, 0 ≤ P i j d ∧ P i j d ≤ 1) ∧
      (∫ p : Ω × Ω, ∑ d, |L p.1 p.2 d - P (f p.1) (g p.2) d| ∂μ.prod μ) < ε := by
  let C : ℝ := Fintype.card D
  have hC : 0 ≤ C := Nat.cast_nonneg _
  let η := ε / (2 * (C + 1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨m,n,f,g,P,S,hf,hg,hs,hsmall,hp,hgood⟩ := grid_outside_small_set μ L hm hb hη
  obtain ⟨x,_⟩ := nonempty_of_measure_ne_zero (by simp : μ Set.univ ≠ 0)
  refine ⟨m,n,Nat.zero_lt_of_lt (f x).isLt,Nat.zero_lt_of_lt (g x).isLt,f,g,P,hf,hg,hp,?_⟩
  have hi := rectangle_error_integrable μ L hm hb f g P hf hg hp
  have hconst : Integrable (fun _ : Ω × Ω => C * η) (μ.prod μ) := integrable_const _
  have hind : Integrable (S.indicator (fun _ => C)) (μ.prod μ) :=
    (integrable_const _).indicator hs
  refine lt_of_le_of_lt (integral_mono hi (hconst.add hind) ?_) ?_
  · intro p
    change (∑ d, |L p.1 p.2 d - P (f p.1) (g p.2) d|) ≤
      C * η + S.indicator (fun _ => C) p
    by_cases h : p ∈ S
    · rw [Set.indicator_of_mem h]
      refine le_trans (b := ∑ _ : D, (1 : ℝ)) (Finset.sum_le_sum fun d _ => ?_) ?_
      · have h1 := hb p.1 p.2 d
        have h2 := hp (f p.1) (g p.2) d
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      · simpa [C] using le_add_of_nonneg_left (mul_nonneg hC hη.le) (a := C)
    · rw [Set.indicator_of_not_mem h, add_zero]
      refine (Finset.sum_le_sum fun d _ => hgood p h d).trans_eq ?_
      simp [C,nsmul_eq_mul]
  · simp only [Pi.add_apply]
    rw [integral_add hconst hind, integral_indicator_const C hs, integral_const,
      measureReal_univ_eq_one, one_smul, smul_eq_mul]
    have hid : η * (2 * (C + 1)) = ε := div_mul_cancel₀ _ (by positivity : 2 * (C + 1) ≠ 0)
    nlinarith [mul_le_mul_of_nonneg_right hsmall.le hC]

end TongWorld.ObserverExtension
end
