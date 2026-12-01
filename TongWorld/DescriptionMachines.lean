import Mathlib

/-! # Machine dependence with an actual partially recursive prefix interpreter
The distinguished-world construction keeps every old program behind one tag
bit. Undefined codes stay undefined, preserving the prefix-free halting domain. -/
namespace TongWorld

def taggedMachine {W : Type*} (U : List Bool → Part W) (w : W) : List Bool → Part W
  | [false] => Part.some w
  | true :: p => U p
  | _ => Part.none

def PrefixFreeMachine {W : Type*} (U : List Bool → Part W) : Prop :=
  ∀ p q, (U p).Dom → (U q).Dom → p <+: q → p = q

theorem taggedMachine_simulates {W : Type*} (U : List Bool → Part W) (w : W)
    (p : List Bool) : taggedMachine U w (true :: p) = U p := rfl

theorem taggedMachine_one_bit {W : Type*} (U : List Bool → Part W) (w : W) :
    ∃ p : List Bool, p.length = 1 ∧ taggedMachine U w p = Part.some w :=
  ⟨[false], rfl, rfl⟩

theorem taggedMachine_prefix_free {W : Type*} (U : List Bool → Part W) (w : W)
    (hU : PrefixFreeMachine U) : PrefixFreeMachine (taggedMachine U w) := by
  intro p q hp hq hpq
  rcases p with _ | ⟨b,p⟩
  · simp [taggedMachine] at hp
  rcases q with _ | ⟨c,q⟩
  · simp [taggedMachine] at hq
  cases b <;> cases c
  · cases p <;> cases q <;> simp_all [taggedMachine]
  · cases p <;> simp_all [taggedMachine]
  · cases q <;> simp_all [taggedMachine]
  · simp only [List.cons_prefix_cons] at hpq
    exact congrArg (List.cons true) (hU p q hp hq hpq.2)

private def taggedDecoder (p : List Bool) : Unit ⊕ Option (List Bool) :=
  if p = [false] then Sum.inl () else
    Sum.inr (if p.head? = some true then some p.tail else none)

private theorem taggedDecoder_primrec : Primrec taggedDecoder := by
  apply Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const [false]))
    (Primrec.const (Sum.inl ()))
  exact Primrec.sumInr.comp (Primrec.ite
    (Primrec.eq.comp Primrec.list_head? (Primrec.const (some true)))
    (Primrec.option_some.comp Primrec.list_tail) (Primrec.const none))

/-- The tagged construction preserves partial recursiveness, including the
nontermination of undefined programs. -/
theorem taggedMachine_partrec {W : Type*} [Primcodable W]
    (U : List Bool → Part W) (w : W) (hU : Partrec U) :
    Partrec (taggedMachine U w) := by
  have hb : Partrec (fun o : Option (List Bool) => (Part.ofOption o).bind U) :=
    Computable.id.ofOption.bind (hU.comp Computable.snd).to₂
  have h := Partrec.sumCasesOn_right taggedDecoder_primrec.to_comp
    (Computable.const w).to₂ (hb.comp Computable.snd).to₂
  apply h.of_eq
  intro p
  rcases p with _ | ⟨b,p⟩
  · simp [taggedDecoder, taggedMachine]
  cases b
  · cases p <;> simp [taggedDecoder, taggedMachine]
  · simp [taggedDecoder, taggedMachine]

/-- Any computable bounded-overhead compiler into U remains such a compiler
into its tagged interpreter, with exactly one extra bit. Consequently the
construction preserves universality whenever U has that compiler property. -/
theorem taggedMachine_preserves_compiler {W : Type*}
    (U V : List Bool → Part W) (w : W) (compile : List Bool → List Bool)
    (hc : Computable compile) (hs : ∀ p, U (compile p) = V p)
    (k : ℕ) (hk : ∀ p, (compile p).length ≤ p.length + k) :
    ∃ compile' : List Bool → List Bool, Computable compile' ∧
      (∀ p, taggedMachine U w (compile' p) = V p) ∧
      ∀ p, (compile' p).length ≤ p.length + (k + 1) := by
  refine ⟨fun p => true :: compile p,
    Computable.list_cons.comp (Computable.const true) hc, ?_, ?_⟩
  · exact hs
  · intro p
    simpa [Nat.add_assoc] using Nat.add_le_add_right (hk p) 1

theorem finite_protocol_computable {A B : Type*} [Primcodable A] [Primcodable B]
    [Finite A] (f : A → B) : Computable f :=
  (Primrec.dom_fintype f).to_comp

open scoped BigOperators

/-- Every finite rational law has an exact classical sampling table. The
uniform seed space contains one block of `count i` seeds for each outcome.
The formula is for the actual projection of the seed, not a postulated law. -/
theorem finite_rational_sampling_table {I : Type*} [Fintype I] [DecidableEq I]
    (count : I → ℕ) (i : I) :
    (∑ seed : (j : I) × Fin (count j),
      if seed.1 = i then (1 / (Fintype.card ((j : I) × Fin (count j)) : ℝ)) else 0) =
        (count i : ℝ) / (∑ j, (count j : ℝ)) := by
  rw [Fintype.sum_sigma]
  simp [Fintype.card_sigma, Finset.sum_ite, mul_comm,
    div_eq_mul_inv]

theorem finite_rational_sampling_normalized {I : Type*} [Fintype I]
    (count : I → ℕ) (h : 0 < ∑ j, count j) :
    (∀ i, 0 ≤ (count i : ℝ) / (∑ j, (count j : ℝ))) ∧
      (∑ i, (count i : ℝ) / (∑ j, (count j : ℝ))) = 1 := by
  have hs : (0 : ℝ) < ∑ j, (count j : ℝ) := by exact_mod_cast h
  exact ⟨fun i => div_nonneg (Nat.cast_nonneg _) hs.le,
    by rw [← Finset.sum_div, div_self hs.ne']⟩

/-- Every normalized nonnegative rational vector is represented by integer
multiplicities with a nonempty finite uniform seed space. -/
theorem rational_law_integer_counts {I : Type*} [Fintype I] [DecidableEq I]
    (q : I → ℚ) (hq : ∀ i, 0 ≤ q i) (hprob : ∑ i, q i = 1) :
    ∃ count : I → ℕ, 0 < ∑ i, count i ∧
      ∀ i, (count i : ℚ) / (∑ j, (count j : ℚ)) = q i := by
  classical
  let D : ℕ := ∏ i, (q i).den
  let c : I → ℕ := fun i => (q i).num.natAbs * ∏ j ∈ Finset.univ.erase i, (q j).den
  have hDpos : 0 < D := Finset.prod_pos (fun i _ => (q i).den_pos)
  have hD (i : I) : D = (q i).den * ∏ j ∈ Finset.univ.erase i, (q j).den :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hc (i : I) : (c i : ℚ) = q i * (D : ℚ) := by
    have hn : ((q i).num.natAbs : ℚ) = ((q i).num : ℚ) := by
      have hi : ((q i).num.natAbs : ℤ) = (q i).num :=
        Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hq i))
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hi
    calc
      (c i : ℚ) = ((q i).num : ℚ) * (∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) := by
        simp only [c, Nat.cast_mul, hn]
      _ = q i * (D : ℚ) := by
        have hd : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
        have hnum : ((q i).num : ℚ) = q i * ((q i).den : ℚ) :=
          (div_eq_iff hd).mp (Rat.num_div_den (q i))
        rw [hD, Nat.cast_mul, ← mul_assoc, ← hnum]
  have hsum : (∑ i, (c i : ℚ)) = (D : ℚ) := by
    simp_rw [hc]
    rw [← Finset.sum_mul, hprob, one_mul]
  have hsumNat : ∑ i, c i = D := by exact_mod_cast hsum
  refine ⟨c, by rwa [hsumNat], fun i => ?_⟩
  rw [hsum, hc, mul_div_cancel_right₀]
  exact_mod_cast hDpos.ne'

/-- Exact realization of an arbitrary finite rational probability vector by
the actual projection of a finite uniform seed. -/
theorem every_rational_law_has_sampling_table {I : Type*} [Fintype I] [DecidableEq I]
    (q : I → ℚ) (hq : ∀ i, 0 ≤ q i) (hprob : ∑ i, q i = 1) :
    ∃ count : I → ℕ, 0 < ∑ i, count i ∧ ∀ i,
      (∑ seed : (j : I) × Fin (count j),
        if seed.1 = i then (1 / (Fintype.card ((j : I) × Fin (count j)) : ℝ)) else 0) =
          (q i : ℝ) := by
  obtain ⟨count,hpos,hcount⟩ := rational_law_integer_counts q hq hprob
  refine ⟨count,hpos,fun i => ?_⟩
  rw [finite_rational_sampling_table]
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_sum] using
    congrArg (fun r : ℚ => (r : ℝ)) (hcount i)

end TongWorld
