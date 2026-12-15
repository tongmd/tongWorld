import TongWorld.TriDetect
import TongWorld.TriRank
import TongWorld.KoszulError
import TongWorld.FlatCut

/-! # Arithmetic cost of certified Koszul minors -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix

variable {m n R d : ℕ} {A F H : Table n ℤ} {δ : ℝ}

def CP (R : ℕ) (A : Table n ℤ) : Prop :=
  ∃ a b c : Fin R → Fin n → ℝ, ∀ i j k, (A i j k:ℝ) = ∑ r, a r i*b r j*c r k

def Grid (d : ℕ) (δ : ℝ) (A H F : Table n ℤ) : Prop :=
  (∀ i j k, F i j k = (d:ℤ)*H i j k - A i j k) ∧
  ∀ i j k, |(F i j k:ℝ)| ≤ (d:ℝ)*δ

theorem CP.turn (h : CP R A) : CP R (turn A) := by
  obtain ⟨a,b,c,ha⟩ := h
  refine ⟨b,c,a,fun i j k => ?_⟩
  rw [TriCut.turn,ha]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem Grid.turn (h : Grid d δ A H F) : Grid d δ (turn A) (turn H) (turn F) :=
  ⟨fun i j k => h.1 k i j,fun i j k => h.2 k i j⟩

theorem CP.modes (h : CP R A) (X Y Z : Fin n → Fin n → ℤ) : CP R (modeChange A X Y Z) := by
  obtain ⟨a,b,c,ha⟩ := h
  exact ⟨_,_,_,fun i j k => (mode_cp_factors (T:=A) a b c
    (fun i j k => (ha i j k).symm) X Y Z i j k).symm⟩

private theorem test_cast (K : Type*) [CommRing K] (s : Fin 3 → Fin n) (u v : Arm n m)
    (T : Table n ℤ) :
    (Int.castRingHom K).mapMatrix (test s T u v) =
      test s (fun i j k => (T i j k:K)) u v := by
  ext i j
  change (test s T u v i j:K) = _
  simp [test,cut,apply_ite Int.cast]

private theorem test_cost (ha : CP R A) (s : Fin 3 → Fin n) (u v : Arm n m) :
    ((Int.castRingHom ℝ).mapMatrix (test s A u v)).rank ≤ 2*R := by
  obtain ⟨a,b,c,h⟩ := ha
  rw [test_cast]
  exact test_rank _ _ _ _ a b c h

private theorem test_zero (hd : 0 < d) (hδ : 0 ≤ δ) (hm : 0 < m)
    (ha : CP R A) (hf : Grid d δ A H F)
    (s : Fin 3 → Fin n) (u v : Arm n m)
    (hlt : (d:ℝ)^R * (((2*m:ℕ):ℝ)*δ)^m < 1) : (test s F u v).det = 0 := by
  have hsize : Fintype.card (Fin m ⊕ Fin m) = 2*m := by simp [two_mul]
  apply singular_grid_sqrt (by omega) hd hδ (test s F u v) (test s H u v) (test s A u v)
    _ (test_cost ha s u v)
  · intro i j
    have hz : 0 ≤ (d:ℝ)*δ := by positivity
    simp only [test,of_apply,cut]
    split_ifs <;> simp [hz,hf.2]
  · have hs : Real.sqrt (Fintype.card (Fin m ⊕ Fin m)) ≤ (Fintype.card (Fin m ⊕ Fin m):ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀
        (by exact_mod_cast (show 1 ≤ Fintype.card (Fin m ⊕ Fin m) by omega)) (by decide)⟩
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hs hδ) _) (by positivity)) ?_
    rw [hsize,Nat.mul_comm 2 m,Nat.mul_comm 2 R,pow_mul,pow_mul,← mul_pow]
    rw [Nat.mul_comm m 2]
    exact pow_lt_one₀ (by positivity) hlt (by decide)
  · ext i j
    change test s F u v i j = (d:ℤ)*test s H u v i j - test s A u v i j
    simp only [test,of_apply,cut,hf.1]
    split_ifs <;> ring

variable {p : ℕ} [Fact p.Prime]

def reduce (p : ℕ) (T : Table n ℤ) : Table n (ZMod p) := fun i j k => (T i j k:ZMod p)

def liftRows (X : Fin n → Fin n → ZMod p) (i j : Fin n) : ℤ := (X i j).val

private theorem detect_lift (h : Detected m (reduce p F)) :
    ∃ (X Y Z : Fin n → Fin n → ZMod p) (s : Fin 3 → Fin n) (u v : Arm n m),
      (test s (modeChange F (liftRows X) (liftRows Y) (liftRows Z)) u v).det ≠ 0 := by
  obtain ⟨X,Y,Z,s,u,v,he⟩ := h
  refine ⟨X,Y,Z,s,u,v,fun hh => he ?_⟩
  have hc : (fun i j k => eval3 (reduce p F) (X i) (Y j) (Z k)) =
      (fun i j k => (modeChange F (liftRows X) (liftRows Y) (liftRows Z) i j k:ZMod p)) := by
    funext i j k
    simp [eval3,reduce,modeChange,liftRows,ZMod.natCast_zmod_val]
  rw [hc,← test_cast,← RingHom.map_det,hh,map_zero]

theorem no_cp_minor (ha : CP R A) (hm : R < m) : ¬ Detected m (reduce p A) := by
  intro h
  obtain ⟨X,Y,Z,s,u,v,he⟩ := detect_lift h
  let W := test s (modeChange A (liftRows X) (liftRows Y) (liftRows Z)) u v
  have hu : IsUnit ((Int.castRingHom ℝ).mapMatrix W) := by
    rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (by change (W.det:ℝ) ≠ 0; exact_mod_cast he)
  have hsize := Matrix.rank_of_isUnit _ hu
  simp only [Fintype.card_sum,Fintype.card_fin] at hsize
  have hle : ((Int.castRingHom ℝ).mapMatrix W).rank ≤ 2*R := test_cost (ha.modes _ _ _) _ _ _
  omega

def Uniform (n p : ℕ) (C : ℝ) : Prop :=
  ∀ (X Y Z : Fin n → Fin n → ZMod p) (F : Table n ℤ) (u : ℝ), 0 ≤ u →
    (∀ i j k, |(F i j k:ℝ)| ≤ u) →
    ∀ i j k, |(modeChange F (liftRows X) (liftRows Y) (liftRows Z) i j k:ℝ)| ≤ C*u

theorem uniform_bound (n p : ℕ) [NeZero p] : ∃ C : ℝ, 1 ≤ C ∧ Uniform n p C := by
  choose f hp hf using fun t : (Fin n → Fin n → ZMod p) ×
    (Fin n → Fin n → ZMod p) × (Fin n → Fin n → ZMod p) =>
    koszul_error_constant (liftRows t.1) (liftRows t.2.1) (liftRows t.2.2)
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 C,le_max_left _ _,fun X Y Z F u hu hF i j k => ?_⟩
  exact (hf (X,Y,Z) F u hu hF i j k).trans
    (mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self _)).trans (le_max_right _ _)) hu)

omit [Fact p.Prime] in
private theorem mode_grid {C : ℝ} (hδ : 0 ≤ δ) (hc : Uniform n p C) (hf : Grid d δ A H F)
    (X Y Z : Fin n → Fin n → ZMod p) :
    Grid d (C*δ) (modeChange A (liftRows X) (liftRows Y) (liftRows Z))
      (modeChange H (liftRows X) (liftRows Y) (liftRows Z))
      (modeChange F (liftRows X) (liftRows Y) (liftRows Z)) := by
  refine ⟨fun i j k => ?_,fun i j k => ?_⟩
  · rw [← koszul_mode_residual]
    exact congrArg (fun W => modeChange W (liftRows X) (liftRows Y) (liftRows Z) i j k)
      (funext fun x => funext fun y => funext fun z => hf.1 x y z)
  · exact (hc X Y Z F _ (by positivity) hf.2 i j k).trans_eq (by ring)

theorem no_error_minor {C : ℝ} (hm : 0 < m) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hC : 1 ≤ C) (hc : Uniform n p C) (ha : CP R A) (hf : Grid d δ A H F)
    (hlt : (d:ℝ)^R * (((2*m:ℕ):ℝ)*(C*δ))^m < 1) : ¬ Detected m (reduce p F) := by
  intro h
  obtain ⟨X,Y,Z,s,u,v,he⟩ := detect_lift h
  exact he (test_zero hd (by positivity) hm (ha.modes _ _ _) (mode_grid hδ hc hf X Y Z) s u v hlt)

end TongWorld.ArithmeticCuts.TriCut
