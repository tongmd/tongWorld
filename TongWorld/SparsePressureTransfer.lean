import TongWorld.SparseConcentration
import TongWorld.SparseQuenchedBounds

/-! # Pressure limits from a common first-moment estimate

The ensembles may be empty at finitely many sizes. A uniform coupling
therefore specifies the draw only for all sufficiently large sizes.
At those sizes the partition is scaled by one factor of two per edge.
-/

open Filter MeasureTheory
open scoped Topology
namespace TongWorld

section Means

variable {I : Type*} [Fintype I]

theorem finiteMean_const (hc : 0 < Fintype.card I) (c : ℝ) :
    finiteMean (fun _ : I => c) = c := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  simp [finiteMean, nsmul_eq_mul, ← mul_assoc, hn]

theorem finiteMean_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    finiteMean f ≤ finiteMean g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem finiteMean_const_mul (c : ℝ) (f : I → ℝ) :
    finiteMean (fun i => c * f i) = c * finiteMean f := by
  rw [finiteMean, finiteMean, ← Finset.mul_sum, mul_left_comm]

theorem finiteMean_const_add (hc : 0 < Fintype.card I) (c : ℝ) (f : I → ℝ) :
    finiteMean (fun i => c + f i) = c + finiteMean f := by
  have h := finiteMean_const hc c
  unfold finiteMean at h ⊢
  rw [Finset.sum_add_distrib, mul_add, h]

/-- Jensen's inequality under a uniform law on any nonempty finite type. -/
theorem finiteMean_log_le (hc : 0 < Fintype.card I) (f : I → ℝ) (hf : ∀ i, 0 < f i) :
    finiteMean (fun i => Real.log (f i)) ≤ Real.log (finiteMean f) := by
  let e := (Fintype.equivFin I).symm
  let c : ℝ := 1 / Fintype.card I
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hp : (∑ _ : Fin (Fintype.card I), c) = 1 := by
    simp [c, nsmul_eq_mul, hn]
  have h := quenched_le_annealed_free_energy (fun _ => c) (fun i => f (e i))
    (fun _ => by unfold c; positivity) hp (fun i => hf (e i))
  rw [← Finset.mul_sum, ← Finset.mul_sum, e.sum_comp (fun i => Real.log (f i)), e.sum_comp f] at h
  exact h

end Means

private theorem sparse_shift_log (k : ℕ) (x : ℝ) (h : 1 ≤ 2^k * x) :
    Real.log (2^k * x) = (k:ℝ) * Real.log 2 + Real.log x := by
  have hx : x ≠ 0 := right_ne_zero_of_mul (zero_lt_one.trans_le h).ne'
  rw [Real.log_mul (by positivity) hx, Real.log_pow]

private theorem sparse_remove_shift {M : ℕ → ℕ} {γ : ℝ} {L Y : ℕ → ℝ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 γ))
    (hY : Tendsto (fun n => Y n / n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, Y n = (M n : ℝ) * Real.log 2 + L n) :
    Tendsto (fun n => L n / n) atTop (𝓝 (-γ * Real.log 2)) := by
  have ht := hY.sub (hM.mul_const (Real.log 2))
  rw [zero_sub, ← neg_mul] at ht
  refine ht.congr' ?_
  filter_upwards [h] with n hn
  rw [hn]
  ring

variable (A : ℕ → Type*) [∀ n, Fintype (A n)]
    (M : ℕ → ℕ) (Z : ∀ n, A n → ℝ) {γ C : ℝ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 γ))
    (hcard : ∀ᶠ n in atTop, 0 < Fintype.card (A n))
    (hlo : ∀ᶠ n in atTop, ∀ g, 1 ≤ (2:ℝ)^(M n) * Z n g)
    (hhi : ∀ᶠ n in atTop, finiteMean (fun g => (2:ℝ)^(M n) * Z n g) ≤ C*n)

include hM hcard hlo hhi

/-- Annealed and quenched pressures have the same limit. -/
theorem sparse_pressure_means :
    Tendsto (fun n => Real.log (finiteMean (Z n)) / n) atTop (𝓝 (-γ * Real.log 2)) ∧
    Tendsto (fun n => finiteMean (fun g => Real.log (Z n g)) / n)
      atTop (𝓝 (-γ * Real.log 2)) := by
  let Y (n : ℕ) (g : A n) := (2:ℝ)^(M n) * Z n g
  have hY : ∀ᶠ n in atTop, 1 ≤ finiteMean (Y n) ∧ finiteMean (Y n) ≤ C*n := by
    filter_upwards [hcard, hlo, hhi] with n hc hl hu
    exact ⟨(finiteMean_const hc 1).ge.trans (finiteMean_mono hl),hu⟩
  have ha := sparse_log_linear_limit (fun n => finiteMean (Y n)) hY
  constructor
  · refine sparse_remove_shift hM ha ?_
    filter_upwards [hY] with n hn
    have hl := hn.1
    simp only [Y, finiteMean_const_mul] at hl ⊢
    exact sparse_shift_log _ _ hl
  · have hq : Tendsto (fun n => finiteMean (fun g => Real.log (Y n g)) / n)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha ?_ ?_
      · filter_upwards [hcard, hlo] with n hc hl
        exact div_nonneg ((finiteMean_const hc 0).ge.trans
          (finiteMean_mono fun i => Real.log_nonneg (hl i))) (Nat.cast_nonneg _)
      · filter_upwards [hcard, hlo] with n hc hl
        exact div_le_div_of_nonneg_right
          (finiteMean_log_le hc (Y n) (fun i => zero_lt_one.trans_le (hl i))) (Nat.cast_nonneg _)
    refine sparse_remove_shift hM hq ?_
    filter_upwards [hcard, hlo] with n hc hl
    have he (g : A n) : Real.log (Y n g) = (M n : ℝ) * Real.log 2 + Real.log (Z n g) :=
      sparse_shift_log _ _ (hl g)
    simp only [he, finiteMean_const_add hc]

/-- Almost sure pressure on an arbitrary probability space. At each sufficiently
large size the random partition must come from a uniform draw of the ensemble.
The draws at distinct sizes can be dependent. -/
theorem sparse_pressure_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ᶠ n in atTop, ∃ G : Ω → A n,
      (∀ g, MeasurableSet {ω | G ω = g} ∧
        μ.real {ω | G ω = g} = 1 / (Fintype.card (A n) : ℝ)) ∧
      ∀ ω, X n ω = Z n (G ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => Real.log (X n ω) / n) atTop (𝓝 (-γ * Real.log 2)) := by
  let Y (n : ℕ) (ω : Ω) := (2:ℝ)^(M n) * X n ω
  have hY : ∀ᶠ n in atTop, (∀ ω, 1 ≤ Y n ω) ∧ Integrable (Y n) μ ∧
      (∫ ω, Y n ω ∂μ) ≤ C * n := by
    filter_upwards [hcard, hlo, hhi, hX] with n _ hl hu hn
    obtain ⟨G,hG,he⟩ := hn
    have h := finiteMean_integral μ G hG (fun g => (2:ℝ)^(M n) * Z n g)
    have heq : Y n = (fun ω => (2:ℝ)^(M n) * Z n (G ω)) := by
      funext ω
      unfold Y
      rw [he]
    rw [heq]
    exact ⟨fun ω => hl (G ω), h.1, h.2.le.trans hu⟩
  filter_upwards [sparse_log_linear_ae μ Y hY] with ω hω
  refine sparse_remove_shift hM hω ?_
  filter_upwards [hY] with n hn
  exact sparse_shift_log _ _ (hn.1 ω)

end TongWorld
