import TongWorld.CutReplication

/-! # Turning a modular diagonal factorization into a cut witness

The diagonal residuals are nonnegative integers after multiplication
by d. A rank-R matrix matching the numerator diagonal modulo md gives
an admissible output without any control on the size of the correction.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {s m d R t : ℕ} {ε : ℝ}

theorem cut_of_diagonal_lift (hd : 0 < d) (w : I → ℕ)
    (hwd : ∀ i, w i ≤ d) (hw : (∑ i, ((w i:ℝ) / d)^2) ≤ ε^2 * Fintype.card I)
    (A : Matrix I I ℤ) (ha : ((Int.castRingHom ℝ).mapMatrix A).rank ≤ R)
    (hc : ∀ i k, ((m*d:ℕ):ℤ) ∣ (A i k - if i = k then ((d-w i:ℕ):ℤ) else 0)) :
    CutFeasible (1 : Matrix I I ℝ) m R d ε := by
  choose g hg using hc
  let Z := ((d:ℝ)⁻¹ • (1 : Matrix I I ℝ)) * (Int.castRingHom ℝ).mapMatrix A
  let E : Matrix I I ℝ := Matrix.of fun i k => if i = k then (w i:ℝ) / d else 0
  have hz (i k : I) : Z i k = (A i k : ℝ) / d := by
    simp [Z, Matrix.smul_mul,div_eq_mul_inv,mul_comm]
  refine ⟨hd,A,Matrix.of (fun i k => -g i k),Z,E,(rank_mul_le_right _ _).trans ha,hz,?_,?_⟩
  · intro i k
    have hp := congrArg (Int.cast : ℤ → ℝ) (hg i k)
    rw [hz,Matrix.of_apply,Int.cast_neg,Matrix.one_apply]
    unfold E
    rw [Matrix.of_apply]
    have hn : (d:ℝ) ≠ 0 := by positivity
    by_cases hik : i = k
    · simp only [if_pos hik,Int.cast_sub,Int.cast_natCast,Nat.cast_sub (hwd i),
        Int.cast_mul,Nat.cast_mul] at hp ⊢
      field_simp
      linarith only [hp]
    · simp only [if_neg hik,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Nat.cast_mul,
        Int.cast_zero] at hp ⊢
      field_simp
      linarith only [hp]
  · rw [identity_energy]
    simpa [E,ite_pow] using hw

private theorem slot_padding {q : ℕ} (hq : q ≤ R) (e : Fin q ↪ Fin s) :
    ∃ f : Fin R ↪ Fin s ⊕ Fin R, ∀ i, Sum.inl (e i) ∈ Set.range f := by
  let a : Fin R ≃ Fin q ⊕ Fin (R-q) :=
    (finCongr (show R = q + (R-q) by omega)).trans finSumFinEquiv.symm
  let u := e.sumMap (Fin.castLEEmb (Nat.sub_le R q))
  refine ⟨a.toEmbedding.trans u,fun i => ⟨a.symm (.inl i),?_⟩⟩
  change u (a (a.symm (.inl i))) = _
  rw [a.apply_symm_apply]
  rfl

theorem cut_slots_diagonal {q : ℕ} (hq : q ≤ R) (b : Fin s → ℕ)
    (w : Fin s → ℕ)
    (hw : ∀ i, w i * t^q ≤ ∏ j, b j ∧ w i ≤ ∏ j, b j ∧ m ∣ (∏ j, b j) - w i)
    (hs : ∀ j, ∃ e : Fin q ↪ Fin s, ∀ i, i ∉ Set.range e → b j ∣ w i) :
    let d := ∏ j, b j
    let v : Fin s ⊕ Fin R → ℕ := Sum.elim w (fun _ => 0)
    (∀ i, v i ≤ d ∧ v i * t^q ≤ d) ∧
    ∀ j : Option (Fin s), ∃ e : Fin R ↪ Fin s ⊕ Fin R,
      ∀ i, i ∉ Set.range e → j.elim m b ∣ d - v i := by
  refine ⟨?_,?_⟩
  · rintro (i|i)
    · exact ⟨(hw i).2.1, (hw i).1⟩
    · simp
  · rintro (_|j)
    · refine ⟨⟨Sum.inr,Sum.inr_injective⟩,?_⟩
      rintro (i|i) hi
      · exact (hw i).2.2
      · exact (hi ⟨i,rfl⟩).elim
    · obtain ⟨e,he⟩ := hs j
      have hb : b j ∣ ∏ k, b k := Finset.dvd_prod_of_mem b (Finset.mem_univ _)
      obtain ⟨f,hf⟩ := slot_padding hq e
      refine ⟨f,?_⟩
      rintro (i|i) hi
      · apply Nat.dvd_sub hb
        refine he i ?_
        rintro ⟨a,rfl⟩
        exact hi (hf a)
      · exact Nat.dvd_sub hb (dvd_zero _)

/-- The error is supported on at most s coordinates. -/
theorem cut_residual_energy {q : ℕ} {x : ℝ} (hx : 1 ≤ x) (hd : 0 < d)
    (he : (x^q)^2 * ε^2 * ((s:ℝ)+R) = s)
    (w : Fin s → ℕ) (hw : ∀ i, w i * t^q ≤ d) (ht : x ≤ (t:ℝ)) :
    let v : Fin s ⊕ Fin R → ℕ := Sum.elim w (fun _ => 0)
    (∑ i, ((v i:ℝ)/d)^2) ≤ ε^2 * Fintype.card (Fin s ⊕ Fin R) := by
  have hp : 0 < x := by linarith
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Nat.cast_zero,zero_div,
    zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero,Fintype.card_sum,
    Fintype.card_fin,Nat.cast_add]
  calc
    _ ≤ ∑ _ : Fin s, (1 / x^q)^2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht q) (Nat.cast_nonneg _)).trans
        (by exact_mod_cast hw i)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,
        one_pow,← mul_div_assoc,mul_one,div_eq_iff (by positivity)]
      exact he.symm.trans (by ring)

/-- Extending the residue system by the correction modulus. -/
theorem cut_adjoin_modulus (b : Fin s → ℕ) (hb : ∀ j, Nat.Coprime m (b j))
    (hp : Pairwise (fun i j => Nat.Coprime (b i) (b j))) :
    Pairwise (fun i j : Option (Fin s) => Nat.Coprime (i.elim m b) (j.elim m b)) := by
  rintro (_|i) (_|j) h
  · exact (h rfl).elim
  · exact hb j
  · exact (hb i).symm
  · exact hp fun hij => h (congrArg some hij)

end
end TongWorld.ArithmeticCuts
