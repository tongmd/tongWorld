import TongWorld.QuantumStructure
import TongWorld.POVMBounds

/-! # Entropy decreases with the certified binary spectral overlap

The entropy here is that of the explicit pair ((1+c)/2,(1-c)/2). It is
identified below with the actual binary signal density spectrum already proved
in QuantumStructure. The POVM result is stated for this spectral function;
it does not redefine general matrix von Neumann entropy by an overlap formula.
-/
namespace TongWorld
open scoped BigOperators ComplexOrder

noncomputable def overlapSpectrum (c : ℝ) (b : Bool) : ℝ :=
  if b then (1 + c) / 2 else (1 - c) / 2

theorem overlapSpectrum_entropy (c : ℝ) :
    finiteEntropy (overlapSpectrum c) = Real.binEntropy ((1 + c) / 2) := by
  have hsub : 1 - (1 + c) / 2 = (1 - c) / 2 := by ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hsub]
  simp only [finiteEntropy, overlapSpectrum, Fintype.sum_bool, Bool.false_eq_true,
    ↓reduceIte, Real.negMulLog]
  ring

theorem overlapSpectrum_entropy_strictAnti :
    StrictAntiOn (fun c => finiteEntropy (overlapSpectrum c)) (Set.Icc (0 : ℝ) 1) := by
  intro c hc d hd hcd
  change finiteEntropy (overlapSpectrum d) < finiteEntropy (overlapSpectrum c)
  rw [overlapSpectrum_entropy, overlapSpectrum_entropy]
  apply Real.binEntropy_strictAntiOn
  · constructor <;> norm_num at * <;> linarith [hc.1, hc.2]
  · constructor <;> norm_num at * <;> linarith [hd.1, hd.2]
  · linarith

theorem binarySignalSpectrum_eq_overlap (p : ℝ) :
    binarySignalSpectrum p = overlapSpectrum (2 * Real.sqrt (p * (1 - p))) := by
  ext b
  cases b <;> simp [binarySignalSpectrum, overlapSpectrum] <;> ring

/-- Entropy optimization for the actual binary signal density spectra, not
merely a bound on the encoding's state dimension. -/
theorem binarySignal_entropy_overlap_order (p q : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hoverlap : Real.sqrt (q * (1 - q)) ≤ Real.sqrt (p * (1 - p))) :
    finiteEntropy (binarySignalSpectrum p) ≤ finiteEntropy (binarySignalSpectrum q) := by
  rw [binarySignalSpectrum_eq_overlap, binarySignalSpectrum_eq_overlap]
  apply overlapSpectrum_entropy_strictAnti.antitoneOn
  · constructor
    · positivity
    · have hsq := Real.sq_sqrt (mul_nonneg hq (sub_nonneg.mpr hq1))
      nlinarith [sq_nonneg (q - 1 / 2), Real.sqrt_nonneg (q * (1 - q))]
  · constructor
    · positivity
    · have hsq := Real.sq_sqrt (mul_nonneg hp (sub_nonneg.mpr hp1))
      nlinarith [sq_nonneg (p - 1 / 2), Real.sqrt_nonneg (p * (1 - p))]
  · linarith

/-- For normalized measurement distributions, the classical overlap itself
lies in [0,1], including zero-probability outcomes. -/
theorem distribution_overlap_le_one {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    (∑ i, Real.sqrt (p i * q i)) ≤ 1 := by
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hp hq
  simp only [hp1, hq1, Real.sqrt_one, one_mul] at h
  simpa only [Real.sqrt_mul (hp _)] using h

/-- The actual POVM overlap bound implies the corresponding lower bound for
the two-eigenvalue entropy function. -/
theorem povm_binary_spectral_entropy_bound {n ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype ι]
    (E : ι → Matrix n n ℂ) (hpos : ∀ j, (E j).PosSemidef)
    (hsum : ∑ j, E j = 1) (u v : n → ℂ)
    (hu : dotProduct (star u) u = 1) (hv : dotProduct (star v) v = 1) :
    finiteEntropy (overlapSpectrum
      (∑ j, Real.sqrt ((effectForm (E j) u u).re * (effectForm (E j) v v).re))) ≤
      finiteEntropy (overlapSpectrum ‖dotProduct (star u) v‖) := by
  obtain ⟨hpu, hsu⟩ := povm_probabilities E hpos hsum u hu
  obtain ⟨hpv, hsv⟩ := povm_probabilities E hpos hsum v hv
  have hbound := distribution_overlap_le_one _ _ hpu hpv hsu hsv
  have hoverlap := povm_overlap_bound E hpos hsum u v
  apply overlapSpectrum_entropy_strictAnti.antitoneOn
  · exact ⟨norm_nonneg _, hoverlap.trans hbound⟩
  · exact ⟨Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _, hbound⟩
  · exact hoverlap

end TongWorld
