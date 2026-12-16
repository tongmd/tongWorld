import TongWorld.DuoBridge
import TongWorld.KoszulLower

/-! # A denominator bound from two independent parameters -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix TriCut
variable {n p R L d : ℕ} {A H F : Table n ℤ} {δ C : ℝ}

/-- A nonsingular integer minor suffices even when its reduction vanishes. -/
private theorem integer_minor_volume (hd : 0 < d) (hδ : 0 ≤ δ) (hL : 0 < L)
    (ha : CP R A) (hf : Grid d δ A H F)
    (s : Fin 3 → Fin n) (u v : Arm n L) (hdet : (test s F u v).det ≠ 0) :
    1 ≤ (d:ℝ)^R * (Real.sqrt ((2*L:ℕ):ℝ)*δ)^L := by
  by_contra! hlt
  have hsize : Fintype.card (Fin L ⊕ Fin L) = 2*L := by simp [two_mul]
  apply hdet
  apply singular_grid_sqrt (R:=2*R) (by omega) hd hδ (test s F u v) (test s H u v) (test s A u v)
  · ext i j
    change test s F u v i j = (d:ℤ)*test s H u v i j - test s A u v i j
    simp only [test,of_apply,cut,hf.1]
    split_ifs <;> ring
  · have hcast : (Int.castRingHom ℝ).mapMatrix (test s A u v) =
        test s (fun i j k => (A i j k:ℝ)) u v := by
      ext i j
      change (test s A u v i j:ℝ) = _
      simp [test,cut,apply_ite Int.cast]
    obtain ⟨a,b,c,h⟩ := ha
    rw [hcast]
    exact test_rank _ _ _ _ a b c h
  · intro i j
    have hz : 0 ≤ (d:ℝ)*δ := by positivity
    simp only [test,of_apply,cut]
    split_ifs <;> simp [hz,hf.2]
  · rw [hsize,Nat.mul_comm 2 L,Nat.mul_comm 2 R,pow_mul,pow_mul,← mul_pow]
    rw [Nat.mul_comm L 2]
    exact pow_lt_one₀ (by positivity) hlt (by decide)

/-- The possible changes of coordinates form a finite family. -/
private def DuoBound (n p L : ℕ) (C : ℝ) : Prop :=
  ∀ (X Y U W : Fin n → V n (ZMod p)) (s t : Fin (Fintype.card (Fin L ⊕ Fin L)+1))
    (F : Table n ℤ) (u : ℝ), 0 ≤ u →
    (∀ i j k, |(F i j k:ℝ)| ≤ u) →
    ∀ i j k, |(paramChange F (duoRows X Y U W (s.val:ℤ) (t.val:ℤ)) i j k:ℝ)| ≤ C*u

private theorem duo_bound (n p L : ℕ) [NeZero p] :
    ∃ C : ℝ, 0 < C ∧ DuoBound n p L C := by
  let M := Fin n → V n (ZMod p)
  let I := Fin (Fintype.card (Fin L ⊕ Fin L)+1)
  choose f _ hf using fun a : (M × M) × (M × M) × (I × I) =>
    koszul_error_constant
      (duoRows a.1.1 a.1.2 a.2.1.1 a.2.1.2 (a.2.2.1.val:ℤ) (a.2.2.2.val:ℤ))
      (paramId n) (paramId n)
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 C,by positivity,fun X Y U W s t F u hu hF i j k => ?_⟩
  exact (hf ((X,Y),(U,W),(s,t)) F u hu hF i j k).trans
    (mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self _)).trans (le_max_right _ _)) hu)

variable [NeZero n] [Fact p.Prime]

private theorem duo_volume (hn : 3 ≤ n) (hL : 0 < L)
    (hd : 0 < d) (hδ : 0 ≤ δ) (hC : 0 < C) (hc : DuoBound n p L C)
    (ha : CP R A) (hf : Grid d δ A H F)
    {z : ZMod p} (h : DuoParam L (z • reduce p F)) :
    1 ≤ (d:ℝ)^R * (Real.sqrt ((2*L:ℕ):ℝ)*(C*δ))^L := by
  obtain ⟨X,Y,P,Q,r,t,s,u,v,hdet⟩ := duo_bridge hn F z h
  let U := duoRows X Y P Q (r.val:ℤ) (t.val:ℤ)
  have hg : Grid d (C*δ) (paramChange A U) (paramChange H U) (paramChange F U) := by
    refine ⟨fun i j k => ?_,fun i j k => ?_⟩
    · unfold paramChange
      rw [← koszul_mode_residual]
      exact congrArg (fun W => modeChange W U (paramId n) (paramId n) i j k)
        (funext fun a => funext fun b => funext fun c => hf.1 a b c)
    · exact (hc X Y P Q r t F _ (by positivity) hf.2 i j k).trans_eq (by ring)
  exact integer_minor_volume hd (by positivity) hL (ha.modes U (paramId n) (paramId n)) hg s u v hdet

/-- A test over two rational function fields gives a uniform bound
for moduli divisible by p and denominators coprime to p. -/
theorem duo_lower {t : ℕ} (hn : n=p^t) (hn' : 3 ≤ n) (hL : 0 < L)
    (detect : DuoTest n R L (ZMod p)) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^L := by
  obtain ⟨C,hC,hc⟩ := duo_bound n p L
  apply koszul_transfer (K:=Real.sqrt ((2*L:ℕ):ℝ)*C) Fact.out hn (by positivity)
  intro d δ hd hu hδ A H F a b c ha hf he ht
  rw [mul_assoc]
  let z := (d:ZMod p)⁻¹
  have hd' : (d:ZMod p) ≠ 0 := mt (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hu
  have hs : Splits (z • reduce p A) (z • reduce p F) := by
    intro i j k
    have ht' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (ht i j k)
    change (d:ZMod p)⁻¹ * (A i j k:ZMod p) + (d:ZMod p)⁻¹ * (F i j k:ZMod p) = _
    rw [← mul_add,hf,Int.cast_sub,Int.cast_mul,Int.cast_natCast,add_sub_cancel,
      inv_mul_cancel_left₀ hd',ht']
    simp only [topSum,apply_ite Int.cast,Int.cast_one,Int.cast_zero]
    exact if_congr (by omega) rfl rfl
  have hr (U : Table n ℤ) (hU : CP R U) : (flat (z • reduce p U)).rank ≤ R := by
    obtain ⟨a,b,c,h⟩ := hU
    apply (koszul_scale z (flat (reduce p U))).trans
    apply (flat_rank_mod (p:=p) Fact.out (flat U)).trans
    exact flat_cp_rank Nat.one_pos a b c U (by simp [h])
  have hA : CP R A := ⟨a,b,c,ha⟩
  have hF : Grid d δ A H F := ⟨hf,he⟩
  rcases detect hs (hr _ hA) (hr _ hA.turn) (hr _ hA.turn.turn) with h|h|h
  · exact duo_volume hn' hL hd hδ.le hC hc hA hF (z:=z) h
  · exact duo_volume hn' hL hd hδ.le hC hc hA.turn hF.turn (z:=z) h
  · exact duo_volume hn' hL hd hδ.le hC hc hA.turn.turn hF.turn.turn (z:=z) h

end TongWorld.ArithmeticCuts.Pencil
