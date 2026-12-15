import TongWorld.ArithmeticCuts
import TongWorld.RecordMerge

/-!
# Arithmetic cost of merging endpoint records

A Latin relation has one permutation matrix on every coordinate slice.
Averaging the integral perturbation over these disjoint slices saves a
factor equal to the alphabet size in the energy allowance. The interface
bound adds dimensions across finitely many networks. Its single-network
corollary adds the three wire lengths in bits.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical
noncomputable section

variable {I : Type*}

def Latin (P : I → I → I → Prop) : Prop :=
  (∀ i j, ∃! k, P i j k) ∧ (∀ j k, ∃! i, P i j k) ∧ (∀ k i, ∃! j, P i j k)

theorem Latin.rotate_once {P : I → I → I → Prop} (hp : Latin P) :
    Latin (fun j k i => P i j k) := ⟨hp.2.1, hp.2.2, hp.1⟩

theorem Latin.slice {P : I → I → I → Prop} (hp : Latin P) (j : I) :
    ∃ σ : I ≃ I, ∀ i k, P i j (σ k) ↔ i = k := by
  choose f hf using fun i => (hp.1 i j).exists
  have bij : Function.Bijective f := by
    constructor
    · intro i k he
      exact (hp.2.1 j (f k)).unique (he ▸ hf i) (hf k)
    · intro k
      obtain ⟨i, hi, _⟩ := hp.2.1 j k
      exact ⟨i, (hp.1 i j).unique (hf i) hi⟩
  exact ⟨Equiv.ofBijective f bij, fun i k =>
    ⟨fun h => (hp.2.1 j (f k)).unique h (hf k), fun h => h.symm ▸ hf k⟩⟩

/-- Exact endpoint merging forces a Latin relation. No algebraic
structure on the record alphabet has to be specified. -/
theorem exact_latin {G : Type*} [Group G] [MulAction G I] (o : I)
    (reach : Function.Surjective (fun g : G => g • o))
    {D : I → I → I} (hD : RecordMerge.Exact G o D) :
    Latin (fun i j k => D i j = k) := by
  have left (x : I) : Function.Bijective (D x) := by
    obtain ⟨g, rfl⟩ := reach x
    have h : D (g • o) = fun y => g • y := by
      funext y
      obtain ⟨u, rfl⟩ := reach y
      exact (hD g u).1.trans (mul_smul g u o)
    rw [h]
    exact MulAction.bijective g
  have comm (x y : I) : D x y = D y x := by
    obtain ⟨g, rfl⟩ := reach x
    obtain ⟨u, rfl⟩ := reach y
    exact (hD g u).1.trans (hD u g).2.symm
  refine ⟨fun i j => ⟨D i j, rfl, fun _ h => h.symm⟩, ?_, ?_⟩
  · intro j k
    simp_rw [comm _ j]
    exact (Function.bijective_iff_existsUnique _).mp (left j) k
  · exact fun k i => (Function.bijective_iff_existsUnique _).mp (left i) k

section Sum
variable [Fintype I] [DecidableEq I]
    {S : Type*} [Fintype S] {X Y Z : S → Type*}
    [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)] [∀ s, Fintype (Z s)]
    (a : ∀ s, I → X s → Y s → ℝ) (b : ∀ s, I → Y s → Z s → ℝ)
    (c : ∀ s, I → Z s → X s → ℝ)
    {g e : I → I → I → ℤ} {m : ℕ} {δ : ℝ} {P : I → I → I → Prop}

/-- Product of alphabet size and the deficit of this cut. Each slice
tests all records independently of the other slices. -/
theorem latin_sum_interface (hm : 1 < m) (hp : Latin P)
    (h : ∀ i j k, (∑ s, triangle (a s) (b s) (c s) i j k) +
      (m : ℝ) * g i j k + δ * e i j k = if P i j k then 1 else 0) :
    (Fintype.card I : ℝ) *
      ((Fintype.card I : ℝ) - ∑ s, (Fintype.card (X s) : ℝ) * Fintype.card (Y s))
        ≤ errorMass e := by
  let L : Matrix I (Σ s, X s × Y s) ℝ := Matrix.of fun i p => a p.1 i p.2.1 p.2.2
  unfold errorMass
  rw [Finset.sum_comm (f := fun i j => ∑ k, (e i j k : ℝ)^2)]
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨σ, hσ⟩ := hp.slice j
  let R : Matrix (Σ s, X s × Y s) I ℝ :=
    Matrix.of fun p k => ∑ z, b p.1 j p.2.2 z * c p.1 (σ k) z p.2.1
  let E : Matrix I I ℤ := Matrix.of fun i k => e i j (σ k)
  let G : Matrix I I ℤ := Matrix.of fun i k => g i j (σ k)
  have ht (i k : I) : (L * R) i k = ∑ s, triangle (a s) (b s) (c s) i j (σ k) := by
    simp [Matrix.mul_apply, L, R, Fintype.sum_sigma, Fintype.sum_prod_type,
      triangle, Finset.mul_sum, mul_assoc]
  have hi := interface_bound hm L R G E δ (fun i k => by
    rw [ht]; simpa [G, E, hσ] using h i j (σ k))
  have he : energy E = ∑ i, ∑ k, (e i j k : ℝ)^2 :=
    Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun k => (e i j k : ℝ)^2)
  simp only [he, Fintype.card_sigma, Fintype.card_prod, Nat.cast_sum, Nat.cast_mul] at hi
  simp only [Finset.card_univ]
  linarith

end Sum

section Single
variable [Fintype I] [DecidableEq I] {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    {a : I → X → Y → ℝ} {b : I → Y → Z → ℝ} {c : I → Z → X → ℝ}
    {g e : I → I → I → ℤ} {m : ℕ} {δ : ℝ} {P : I → I → I → Prop}

theorem latin_interface (hm : 1 < m) (hp : Latin P)
    (h : ∀ i j k, triangle a b c i j k + (m : ℝ) * g i j k + δ * e i j k =
      if P i j k then 1 else 0) :
    (Fintype.card I : ℝ) *
      ((Fintype.card I : ℝ) - (Fintype.card X : ℝ) * Fintype.card Y) ≤ errorMass e := by
  simpa using latin_sum_interface (X := fun _ : Unit => X) (Y := fun _ => Y)
    (Z := fun _ => Z) (fun _ => a) (fun _ => b) (fun _ => c) (g := g) (e := e)
    (δ := δ) hm hp (by simpa using h)

/-- Losing even one bit on any interface costs at least half of the
squared mass of a Latin relation, in grid units. -/
theorem latin_bit_cut {n x y : ℕ} (hm : 1 < m) (hp : Latin P)
    (h : ∀ i j k, triangle a b c i j k + (m : ℝ) * g i j k + δ * e i j k =
      if P i j k then 1 else 0) (he : 2 * errorMass e < ((2 : ℝ)^n)^2)
    (hi : Fintype.card I = 2^n) (hx : Fintype.card X = 2^x)
    (hy : Fintype.card Y = 2^y) : n ≤ x + y := by
  have ha := latin_interface hm hp h
  simp only [hi, hx, hy, Nat.cast_pow, Nat.cast_ofNat, ← pow_add] at ha
  by_contra! hn
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show x+y+1 ≤ n from hn)
  rw [pow_succ] at hh
  nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^n)]

/-- Resource bound on the graph tensor of an actual endpoint decoder.
Faithfulness and commutativity are unnecessary extra assumptions here. -/
theorem merge_bits {G : Type*} [Group G] [MulAction G I] (o : I)
    (reach : Function.Surjective (fun g : G => g • o))
    {D : I → I → I} (hD : RecordMerge.Exact G o D)
    {n x y z : ℕ} (hm : 1 < m)
    (h : ∀ i j k, triangle a b c i j k + (m : ℝ) * g i j k + δ * e i j k =
      if D i j = k then 1 else 0) (he : 2 * errorMass e < ((2 : ℝ)^n)^2)
    (hi : Fintype.card I = 2^n) (hx : Fintype.card X = 2^x)
    (hy : Fintype.card Y = 2^y) (hz : Fintype.card Z = 2^z) :
    n ≤ x + y ∧ n ≤ y + z ∧ n ≤ z + x ∧ 3 * n ≤ 2 * (x + y + z) := by
  have hp := exact_latin o reach hD
  have h₁ := latin_bit_cut (a := a) (b := b) (c := c) (g := g) (e := e) (δ := δ) hm hp (fun i j k => by rw [h i j k]; by_cases hh : D i j = k <;> simp [hh]) he hi hx hy
  have h₂ := latin_bit_cut (a := b) (b := c) (c := a) (g := fun j k i => g i j k)
    (e := fun j k i => e i j k) (δ := δ) hm hp.rotate_once
    (fun j k i => by rw [rotate a b c i j k]; rw [h i j k]; by_cases hh : D i j = k <;> simp [hh])
    (by rw [rotate_mass e]; exact he) hi hy hz
  have h₃ := latin_bit_cut (a := c) (b := a) (c := b) (g := fun k i j => g i j k)
    (e := fun k i j => e i j k) (δ := δ) hm hp.rotate_once.rotate_once
    (fun k i j => by rw [← rotate c a b k i j]; rw [h i j k]; by_cases hh : D i j = k <;> simp [hh])
    (by rw [rotate_mass (fun j k i => e i j k), rotate_mass e]; exact he) hi hz hx
  exact ⟨h₁, h₂, h₃, by omega⟩

end Single
end
end TongWorld.ArithmeticCuts
