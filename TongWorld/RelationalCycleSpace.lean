import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin

/-! # Incidence constraints and finite homology -/

namespace TongWorld

open scoped BigOperators
open Module

noncomputable section

local instance {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [Finite V] (S : Submodule K V) : Fintype S := Fintype.ofFinite S

theorem finite_field_linear_constraint_card {K : Type*} [Field K] [Fintype K]
    {m r : ℕ} (M : (Fin m → K) →ₗ[K] (Fin r → K)) [Fintype (LinearMap.ker M)] :
    Fintype.card (LinearMap.ker M) =
      Fintype.card K ^ (m - finrank K (LinearMap.range M)) := by
  have h := M.finrank_range_add_finrank_ker
  simp at h
  rw [Module.card_eq_pow_finrank (K := K)]
  congr 1
  omega

theorem f2_linear_constraint_card {m r : ℕ}
    (M : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) :
    Fintype.card (LinearMap.ker M) = 2 ^ (m - finrank (ZMod 2) (LinearMap.range M)) := by
  classical
  simpa using finite_field_linear_constraint_card M

/-- Each edge contributes its coefficient at both endpoints. -/
def graphBoundary {m n : ℕ} (E : Fin m → Fin n × Fin n) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x v := ∑ e, ((if (E e).1 = v then 1 else 0) +
    (if (E e).2 = v then 1 else 0)) * x e
  map_add' x y := by
    ext v
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring

theorem graph_incidence_boundary_parity {m n : ℕ} (E : Fin m → Fin n × Fin n)
    (x : Fin m → ZMod 2) : ∑ v, graphBoundary E x v = 0 := by
  change ∑ v : Fin n, ∑ e : Fin m,
    ((if (E e).1 = v then 1 else 0) + (if (E e).2 = v then 1 else 0)) * x e = 0
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem isolated_single_defect_impossible {m n : ℕ} (E : Fin m → Fin n × Fin n)
    (x : Fin m → ZMod 2) :
    (Finset.univ.filter fun v => graphBoundary E x v ≠ 0).card ≠ 1 := by
  intro h
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
  have hne : graphBoundary E x v ≠ 0 := by
    have : v ∈ Finset.univ.filter (fun w => graphBoundary E x w ≠ 0) := by simp [hv]
    simpa using this
  have hz : ∑ w ∈ Finset.univ.filter (fun w => graphBoundary E x w ≠ 0),
      graphBoundary E x w = 0 := by
    rw [Finset.sum_filter]
    convert graph_incidence_boundary_parity E x using 1
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : graphBoundary E x w = 0 <;> simp [hw]
  simp [hv, hne] at hz

theorem graph_boundary_even_support {m n : ℕ} (E : Fin m → Fin n × Fin n)
    (x : Fin m → ZMod 2) :
    Even (Finset.univ.filter fun v => graphBoundary E x v ≠ 0).card := by
  apply ZMod.eq_zero_iff_even.mp
  rw [show ((Finset.univ.filter fun v => graphBoundary E x v ≠ 0).card : ZMod 2) =
      ∑ v ∈ Finset.univ.filter (fun v => graphBoundary E x v ≠ 0), (1 : ZMod 2) by simp,
    Finset.sum_filter]
  convert graph_incidence_boundary_parity E x using 1
  apply Finset.sum_congr rfl
  intro v _
  generalize graphBoundary E x v = a
  have ha : ∀ a : ZMod 2, (if a ≠ 0 then (1 : ZMod 2) else 0) = a := by decide
  exact ha a

theorem graph_cycle_space_card {m n : ℕ} (E : Fin m → Fin n × Fin n) :
    let c := finrank (ZMod 2) (LinearMap.ker (graphBoundary E).dualMap)
    Fintype.card (LinearMap.ker (graphBoundary E)) = 2 ^ (m - (n - c)) := by
  dsimp
  rw [f2_linear_constraint_card]
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq ((LinearMap.range (R := ZMod 2) (graphBoundary E)))
  rw [← LinearMap.ker_dualMap_eq_dualAnnihilator_range] at hd
  simp at hd
  congr 2
  omega

/-- Connected components of the undirected graph underlying the edge list. -/
abbrev EdgeComponents {m n : ℕ} (E : Fin m → Fin n × Fin n) :=
  Quot fun a b => ∃ e, (E e).1 = a ∧ (E e).2 = b

private def componentPairing {m n : ℕ} (E : Fin m → Fin n × Fin n)
    (g : EdgeComponents E → ZMod 2) : Module.Dual (ZMod 2) (Fin n → ZMod 2) where
  toFun x := ∑ v, x v * g (Quot.mk _ v)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

private theorem componentPairing_boundary {m n : ℕ} (E : Fin m → Fin n × Fin n)
    (g : EdgeComponents E → ZMod 2) (x : Fin m → ZMod 2) :
    componentPairing E g (graphBoundary E x) = 0 := by
  change ∑ v : Fin n, (∑ e : Fin m,
    ((if (E e).1 = v then 1 else 0) + (if (E e).2 = v then 1 else 0)) * x e) *
      g (Quot.mk _ v) = 0
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  have he : (Quot.mk _ (E e).1 : EdgeComponents E) = Quot.mk _ (E e).2 :=
    Quot.sound ⟨e,rfl,rfl⟩
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, he]
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem map_single_boundary {m n : ℕ} (E : Fin m → Fin n × Fin n) (e : Fin m) :
    graphBoundary E (Pi.single e 1) = Pi.single (E e).1 1 + Pi.single (E e).2 1 := by
  ext v
  change (∑ i : Fin m, ((if (E i).1 = v then 1 else 0) +
    (if (E i).2 = v then 1 else 0)) * (Pi.single e (1 : ZMod 2) : Fin m → ZMod 2) i) = _
  rw [Finset.sum_eq_single e]
  · simp [Pi.single, Function.update, eq_comm]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private def dualToComponent {m n : ℕ} (E : Fin m → Fin n × Fin n)
    (f : LinearMap.ker (graphBoundary E).dualMap) : EdgeComponents E → ZMod 2 :=
  Quot.lift (fun v => f.1 (Pi.single v 1)) (by
    rintro a b ⟨e,ha,hb⟩
    have hz := LinearMap.mem_ker.mp f.2
    have hzero := DFunLike.congr_fun hz (Pi.single e (1 : ZMod 2))
    change f.1 (graphBoundary E (Pi.single e 1)) = 0 at hzero
    rw [map_single_boundary, map_add, ha,hb] at hzero
    have h₂ : ∀ x y : ZMod 2, x+y = 0 → x=y := by decide
    exact h₂ _ _ hzero)

private def componentDualEquiv {m n : ℕ} (E : Fin m → Fin n × Fin n) :
    (EdgeComponents E → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker (graphBoundary E).dualMap where
  toFun g := ⟨componentPairing E g, LinearMap.mem_ker.mpr
    (LinearMap.ext fun x => componentPairing_boundary E g x)⟩
  invFun := dualToComponent E
  left_inv g := by
    funext c
    refine Quot.inductionOn c fun v => ?_
    change (∑ i : Fin n, (Pi.single v (1 : ZMod 2) : Fin n → ZMod 2) i * g (Quot.mk _ i)) = g (Quot.mk _ v)
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  right_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (∑ v : Fin n, x v * f.1 (Pi.single v 1)) = f.1 x
    simp_rw [← smul_eq_mul, ← map_smul, ← map_sum]
    congr 1
    calc
      (∑ v : Fin n, x v • (Pi.single v (1 : ZMod 2) : Fin n → ZMod 2)) =
          ∑ v : Fin n, (Pi.single v (x v) : Fin n → ZMod 2) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      _ = x := Finset.univ_sum_single x
  map_add' g h := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    simp [componentPairing, mul_add, Finset.sum_add_distrib]
  map_smul' a g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (∑ v : Fin n, x v * (a * g (Quot.mk _ v))) =
      a * ∑ v : Fin n, x v * g (Quot.mk _ v)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring

theorem graph_dual_kernel_counts_components {m n : ℕ} (E : Fin m → Fin n × Fin n)
    [Fintype (EdgeComponents E)] :
    finrank (ZMod 2) (LinearMap.ker (graphBoundary E).dualMap) =
      Fintype.card (EdgeComponents E) := by
  rw [← (componentDualEquiv E).finrank_eq, Module.finrank_fintype_fun_eq_card]

theorem connected_graph_incidence_rank {m n : ℕ} (E : Fin m → Fin n × Fin n)
    [Unique (EdgeComponents E)] : finrank (ZMod 2) (LinearMap.range (graphBoundary E)) = n-1 := by
  classical
  letI : Fintype (EdgeComponents E) := Fintype.ofFinite _
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (graphBoundary E))
  rw [← LinearMap.ker_dualMap_eq_dualAnnihilator_range, graph_dual_kernel_counts_components] at hd
  simp at hd
  omega

def graphBoundariesInCycles {C₂ C₁ C₀ : Type*}
    [AddCommGroup C₂] [Module (ZMod 2) C₂] [AddCommGroup C₁] [Module (ZMod 2) C₁]
    [AddCommGroup C₀] [Module (ZMod 2) C₀]
    (d₂ : C₂ →ₗ[ZMod 2] C₁) (d₁ : C₁ →ₗ[ZMod 2] C₀) :
    Submodule (ZMod 2) (LinearMap.ker d₁) :=
  (LinearMap.range d₂).comap (LinearMap.ker d₁).subtype

theorem chain_complex_homology_card {C₂ C₁ C₀ : Type*}
    [AddCommGroup C₂] [Module (ZMod 2) C₂] [AddCommGroup C₁] [Module (ZMod 2) C₁]
    [AddCommGroup C₀] [Module (ZMod 2) C₀]
    (d₂ : C₂ →ₗ[ZMod 2] C₁) (d₁ : C₁ →ₗ[ZMod 2] C₀) (hd : d₁.comp d₂ = 0)
    [Fintype (LinearMap.ker d₁)] [Fintype (LinearMap.range d₂)]
    [Fintype ((LinearMap.ker d₁) ⧸ graphBoundariesInCycles d₂ d₁)] :
    let Z := LinearMap.ker d₁
    let B := LinearMap.range d₂
    let H := Z ⧸ graphBoundariesInCycles d₂ d₁
    Fintype.card Z = Fintype.card B * Fintype.card H ∧
      finrank (ZMod 2) H = finrank (ZMod 2) Z - finrank (ZMod 2) B := by
  classical
  dsimp
  let Z := LinearMap.ker d₁
  let B := LinearMap.range d₂
  let B' := graphBoundariesInCycles d₂ d₁
  have hBZ : B ≤ Z := LinearMap.range_le_ker_iff.mpr hd
  let e : B' ≃ₗ[ZMod 2] B :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hBZ x.2⟩, x.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h := B'.finrank_quotient_add_finrank
  rw [e.finrank_eq] at h
  change finrank (ZMod 2) (Z ⧸ B') + finrank (ZMod 2) B = finrank (ZMod 2) Z at h
  change Fintype.card Z = Fintype.card B * Fintype.card (Z ⧸ B') ∧
    finrank (ZMod 2) (Z ⧸ B') = finrank (ZMod 2) Z - finrank (ZMod 2) B
  constructor
  · rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Z),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := B),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := Z ⧸ B'), ← pow_add, add_comm, h]
  · change finrank (ZMod 2) (Z ⧸ B') = finrank (ZMod 2) Z - finrank (ZMod 2) B
    omega

theorem constraint_rank_blindness_obstruction {m r₁ r₂ : ℕ}
    (M₁ : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r₁ → ZMod 2))
    (M₂ : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r₂ → ZMod 2))
    (h : finrank (ZMod 2) (LinearMap.range M₁) = finrank (ZMod 2) (LinearMap.range M₂)) :
    Fintype.card (LinearMap.ker M₁) = Fintype.card (LinearMap.ker M₂) := by
  rw [f2_linear_constraint_card, f2_linear_constraint_card, h]

/-- Two checks that fix the first two bits. -/
def fixedBitChecks : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun x := ![x 0, x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> rfl
  map_smul' a x := by
    ext i
    fin_cases i <;> rfl

/-- Incidence of two parallel edges in each of two disjoint two-vertex cycles,
with one redundant vertex check removed from each component. -/
def closedLoopChecks : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun x := ![x 0 + x 1, x 2 + x 3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> abel
  map_smul' a x := by
    ext i
    fin_cases i <;> simp [mul_add]

def binarySupportWeight {m : ℕ} (x : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

private theorem rank_two_of_surjective (M : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2))
    (h : Function.Surjective M) : finrank (ZMod 2) (LinearMap.range M) = 2 := by
  rw [LinearMap.range_eq_top.mpr h, finrank_top]
  simp

theorem constraint_rank_blindness_erasure_witness :
    finrank (ZMod 2) (LinearMap.range fixedBitChecks) = 2 ∧
    finrank (ZMod 2) (LinearMap.range closedLoopChecks) = 2 ∧
    Fintype.card (LinearMap.ker fixedBitChecks) = 4 ∧
    Fintype.card (LinearMap.ker closedLoopChecks) = 4 ∧
    (∃ x, fixedBitChecks x = 0 ∧ binarySupportWeight x = 1) ∧
    (∀ x, closedLoopChecks x = 0 → binarySupportWeight x ≠ 1) ∧
    (∃ x, closedLoopChecks x = 0 ∧ binarySupportWeight x = 2) := by
  have h₁ : finrank (ZMod 2) (LinearMap.range fixedBitChecks) = 2 := by
    apply rank_two_of_surjective
    intro y
    refine ⟨![y 0,y 1,0,0], ?_⟩
    funext i
    fin_cases i <;> rfl
  have h₂ : finrank (ZMod 2) (LinearMap.range closedLoopChecks) = 2 := by
    apply rank_two_of_surjective
    intro y
    refine ⟨![y 0,0,y 1,0], ?_⟩
    funext i
    fin_cases i <;> simp [closedLoopChecks]
  refine ⟨h₁,h₂,by rw [f2_linear_constraint_card, h₁]; decide,
    by rw [f2_linear_constraint_card, h₂]; decide, ?_, ?_, ?_⟩
  · refine ⟨![0,0,1,0], ?_, ?_⟩
    · funext i
      fin_cases i <;> rfl
    · decide
  · intro x hx
    have h₀ : x 0 + x 1 = 0 := congrFun hx 0
    have h₁ : x 2 + x 3 = 0 := congrFun hx 1
    intro hw
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hw
    have heb (j : Fin 4) (hj : j ≠ i) : x j = 0 := by
      by_contra hn
      have hm : j ∈ Finset.univ.filter (fun k => x k ≠ 0) := by simp [hn]
      rw [hi] at hm
      exact hj (Finset.mem_singleton.mp hm)
    have hne : x i ≠ 0 := by
      have hm : i ∈ Finset.univ.filter (fun k => x k ≠ 0) := by simp [hi]
      simpa using hm
    fin_cases i
    · exact hne (by simpa only [heb 1 (by decide), add_zero] using h₀)
    · exact hne (by simpa only [heb 0 (by decide), zero_add] using h₀)
    · exact hne (by simpa only [heb 3 (by decide), add_zero] using h₁)
    · exact hne (by simpa only [heb 2 (by decide), zero_add] using h₁)
  · refine ⟨![1,1,0,0], ?_, ?_⟩
    · funext i
      fin_cases i <;> decide
    · decide

end

end TongWorld
