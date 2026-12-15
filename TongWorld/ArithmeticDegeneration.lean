import TongWorld.ArithmeticCuts
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# A binary copy tensor with three singleton interfaces

The correction by an integral multiple of two is unrestricted. After that
correction a rank-one tensor can have arbitrarily small real squared error.
The error in grid units in `triangle_bits` is essential. A second example
loses half of the records in grid units while using the same three interfaces.
-/

namespace TongWorld.ArithmeticCuts
open Filter
noncomputable section

/-- Squared Frobenius error measured after applying the grid spacing. -/
def physicalMass {I : Type*} [Fintype I] (δ : ℝ) (e : I → I → I → ℤ) : ℝ :=
  ∑ i, ∑ j, ∑ k, (δ * (e i j k : ℝ))^2

theorem physicalMass_eq {I : Type*} [Fintype I] (δ : ℝ) (e : I → I → I → ℤ) :
    physicalMass δ e = δ^2 * errorMass e := by
  simp only [physicalMass, errorMass, mul_pow, Finset.mul_sum]

namespace BinaryCopy

/-- M ranges over the positive even integers. -/
def scale (n : ℕ) : ℝ := 2 * ((n : ℝ) + 1)

def spacing (n : ℕ) : ℝ := (scale n)⁻¹ ^ 3

theorem spacing_pos (n : ℕ) : 0 < spacing n := by
  unfold spacing scale
  positivity

/-- With r true indices the contraction is (M³+1)/Mʳ. -/
def factor (n : ℕ) (i : Bool) (_ _ : Unit) : ℝ := if i then (scale n)⁻¹ else 1

def firstFactor (n : ℕ) (i : Bool) (x y : Unit) : ℝ :=
  (scale n ^ 3 + 1) * factor n i x y

/-- At r < 3 subtract M^(3-r) through the modulus two. -/
def correction (n : ℕ) : Bool → Bool → Bool → ℤ
  | false, false, false => -4 * ((n : ℤ) + 1)^3
  | true, false, false | false, true, false | false, false, true => -2 * ((n : ℤ) + 1)^2
  | true, true, false | true, false, true | false, true, true => -((n : ℤ) + 1)
  | true, true, true => 0

/-- Residual coefficients in units of M⁻³. -/
def residual (n : ℕ) : Bool → Bool → Bool → ℤ
  | false, false, false => 0
  | true, false, false | false, true, false | false, false, true => -(2 * ((n : ℤ) + 1))^2
  | true, true, false | true, false, true | false, true, true => -(2 * ((n : ℤ) + 1))
  | true, true, true => -1

theorem approximates (n : ℕ) :
    Approximates (firstFactor n) (factor n) (factor n) (correction n) (residual n) 2 (spacing n) := by
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  intro i j k
  cases i <;> cases j <;> cases k <;>
    norm_num [triangle, firstFactor, factor, correction, residual, spacing, scale] <;>
    (try field_simp) <;> ring

theorem grid_mass (n : ℕ) :
    errorMass (residual n) = 3 * scale n ^ 4 + 3 * scale n ^ 2 + 1 := by
  norm_num [errorMass, Fintype.sum_bool, residual, scale]
  ring

theorem grid_mass_limit :
    Tendsto (fun n => errorMass (residual n)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b] with n hn
  rw [grid_mass]
  have h : (n : ℝ) ≤ scale n ^ 2 := by
    unfold scale
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [sq_nonneg (scale n), sq_nonneg (scale n ^ 2)]

theorem physical_mass (n : ℕ) :
    physicalMass (spacing n) (residual n) =
      3 * (scale n)⁻¹ ^ 2 + 3 * (scale n)⁻¹ ^ 4 + (scale n)⁻¹ ^ 6 := by
  have h : scale n ≠ 0 := by unfold scale; positivity
  rw [physicalMass_eq, grid_mass, spacing]
  field_simp
  ring

private theorem inv_scale_limit : Tendsto (fun n => (scale n)⁻¹) atTop (nhds 0) := by
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b] with n hn
  unfold scale
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem spacing_limit : Tendsto spacing atTop (nhds 0) := by
  unfold spacing
  simpa using inv_scale_limit.pow 3

theorem physical_mass_limit :
    Tendsto (fun n => physicalMass (spacing n) (residual n)) atTop (nhds 0) := by
  have h := inv_scale_limit
  simp_rw [physical_mass]
  simpa using (((h.pow 2).const_mul 3).add ((h.pow 4).const_mul 3)).add (h.pow 6)

/-- All three wires have zero bits for every positive error tolerance. -/
theorem arbitrarily_small_error {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < spacing n ∧ spacing n < ε ∧
      Approximates (firstFactor n) (factor n) (factor n) (correction n) (residual n) 2 (spacing n) ∧
      physicalMass (spacing n) (residual n) < ε := by
  obtain ⟨n, hs, he⟩ := ((spacing_limit.eventually (gt_mem_nhds hε)).and
    (physical_mass_limit.eventually (gt_mem_nhds hε))).exists
  exact ⟨n, spacing_pos n, hs, approximates n, he⟩

/-- At M=2 the real loss is 61/64, strictly below half the alphabet size.
The integer loss is 61. The three singleton wires cannot satisfy the bit bound. -/
theorem finite_witness :
    Approximates (firstFactor 0) (factor 0) (factor 0) (correction 0) (residual 0) 2 (1/8) ∧
    errorMass (residual 0) = 61 ∧ physicalMass (1/8) (residual 0) = 61/64 ∧
    2 * physicalMass (1/8) (residual 0) < (Fintype.card Bool : ℝ) ∧
    ((Fintype.card Unit : ℝ) * Fintype.card Unit * Fintype.card Unit)^2 <
      ((Fintype.card Bool : ℝ) - physicalMass (1/8) (residual 0))^3 := by
  have hs : spacing 0 = 1/8 := by norm_num [spacing, scale]
  refine ⟨hs ▸ approximates 0, ?_⟩
  norm_num [physicalMass_eq, grid_mass, scale]

/-- Keeping the 000 entry alone loses exactly one unit at 111. -/
def zeroFactor (i : Bool) (_ _ : Unit) : ℝ := if i then 0 else 1

def omittedEntry (i j k : Bool) : ℤ := if i && j && k then 1 else 0

/-- Equality in the grid budget already permits three singleton interfaces,
even without a modular correction. -/
theorem grid_boundary_witness :
    Approximates zeroFactor zeroFactor zeroFactor (fun _ _ _ => 0) omittedEntry 2 1 ∧
    2 * errorMass omittedEntry = (Fintype.card Bool : ℝ) := by
  constructor
  · intro i j k
    cases i <;> cases j <;> cases k <;> norm_num [triangle, zeroFactor, omittedEntry]
  · norm_num [errorMass, omittedEntry, Fintype.sum_bool]
    decide

/-- The bit inequality with real loss in place of grid loss fails already
for a binary alphabet and unit wire dimensions at a fixed positive spacing. -/
theorem physical_bits_failure :
    ¬ ∀ (a b c : Bool → Unit → Unit → ℝ) (g e : Bool → Bool → Bool → ℤ)
      (n x y z : ℕ), Approximates a b c g e 2 (1/8) →
      2 * physicalMass (1/8) e < (2:ℝ)^n →
      Fintype.card Bool = 2^n → Fintype.card Unit = 2^x →
      Fintype.card Unit = 2^y → Fintype.card Unit = 2^z →
      3 * n ≤ 2 * (x + y + z) := by
  intro h
  obtain ⟨ha, _, _, he, _⟩ := finite_witness
  have hfalse := h _ _ _ _ _ 1 0 0 0 ha (by simpa using he)
    (by simp) (by simp) (by simp) (by simp)
  norm_num at hfalse

/-- Replacing the strict inequality of `triangle_bits` by a weak inequality
fails even with unit spacing and zero modular correction. -/
theorem weak_grid_bits_failure :
    ¬ ∀ (a b c : Bool → Unit → Unit → ℝ) (e : Bool → Bool → Bool → ℤ)
      (n x y z : ℕ), Approximates a b c (fun _ _ _ => 0) e 2 1 →
      2 * errorMass e ≤ (2:ℝ)^n →
      Fintype.card Bool = 2^n → Fintype.card Unit = 2^x →
      Fintype.card Unit = 2^y → Fintype.card Unit = 2^z →
      3 * n ≤ 2 * (x + y + z) := by
  intro h
  obtain ⟨ha, he⟩ := grid_boundary_witness
  have hfalse := h _ _ _ _ 1 0 0 0 ha (by simpa using he.le)
    (by simp) (by simp) (by simp) (by simp)
  norm_num at hfalse

end BinaryCopy
end
end TongWorld.ArithmeticCuts
