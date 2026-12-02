import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-! # Exact query memory does not identify a semantic structure

An observer stores one memory state and answers arbitrary queries from it.
When the complete answers distinguish worlds, exact retrieval gives the usual
cardinality bound. Conversely every world subset of admissible size has an
actual encoder and decoder. Every subset saturating the memory capacity can
be the observer's exact success set, regardless of which semantic property
that subset represents.

The encoder may access the whole world. The decoder is unrestricted and its
description length is not charged. The result isolates the limitation of a
memory-state budget alone. It does not rule out selection by a separately
specified acquisition, computational or physical task.
-/

namespace TongWorld.CompressionObstruction

variable {W Q A M : Type*}

/-- The observer's actual encoding and query-dependent decoding functions. -/
structure QueryCode (W Q A M : Type*) where
  encode : W → M
  decode : M → Q → A

/-- Correct answers to every query on the specified set of worlds. -/
def ExactOn (answer : W → Q → A) (code : QueryCode W Q A M)
    (s : Finset W) : Prop :=
  ∀ w ∈ s, ∀ q, code.decode (code.encode w) q = answer w q

/-- Query separation forces the memory encoding to be injective on every
set where all queries are answered exactly. No coding class is prescribed. -/
theorem exactOn_injective (answer : W → Q → A)
    (hsep : Function.Injective answer) (code : QueryCode W Q A M)
    (s : Finset W) (hexact : ExactOn answer code s) :
    Function.Injective (fun w : s => code.encode w.1) := by
  intro x y hxy
  apply Subtype.ext
  apply hsep
  funext q
  exact (hexact x.1 x.2 q).symm.trans ((congrArg (fun z => code.decode z q) hxy).trans
    (hexact y.1 y.2 q))

/-- An arbitrary exact observer cannot distinguish more successful worlds
than it has memory states. -/
theorem exactOn_card_le [Fintype M] (answer : W → Q → A)
    (hsep : Function.Injective answer) (code : QueryCode W Q A M)
    (s : Finset W) (hexact : ExactOn answer code s) :
    s.card ≤ Fintype.card M := by
  classical
  simpa using Fintype.card_le_of_injective (fun w : s => code.encode w.1)
    (exactOn_injective answer hsep code s hexact)

/-- Every subset within the memory capacity has an actual lookup encoder and
decoder. The construction does not inspect any semantic property of worlds.
Nonempty memory and answer types only provide unused fallback values. -/
theorem exists_exactOn_of_card_le [Fintype M] [Nonempty M] [Nonempty A]
    (answer : W → Q → A) (s : Finset W) (hcard : s.card ≤ Fintype.card M) :
    ∃ code : QueryCode W Q A M, ExactOn answer code s := by
  classical
  obtain ⟨label⟩ := Function.Embedding.nonempty_of_card_le
    (α := s) (β := M) (by simpa using hcard)
  let encode : W → M := fun w =>
    if hw : w ∈ s then label ⟨w, hw⟩ else Classical.choice inferInstance
  let decode : M → Q → A := fun z =>
    if hz : ∃ w : s, label w = z then answer hz.choose.1
    else fun _ => Classical.choice inferInstance
  refine ⟨⟨encode, decode⟩, ?_⟩
  intro w hw q
  change decode (encode w) q = answer w q
  simp only [encode, dif_pos hw]
  have hz : ∃ v : s, label v = label ⟨w, hw⟩ := ⟨⟨w, hw⟩, rfl⟩
  simp only [decode, dif_pos hz]
  have heq : hz.choose = ⟨w, hw⟩ := label.injective hz.choose_spec
  rw [heq]

/-- Exact feasibility depends only on subset cardinality when the decoder is
unrestricted and the query family distinguishes worlds. -/
theorem exactOn_exists_iff [Fintype M] [Nonempty M] [Nonempty A]
    (answer : W → Q → A) (hsep : Function.Injective answer) (s : Finset W) :
    (∃ code : QueryCode W Q A M, ExactOn answer code s) ↔
      s.card ≤ Fintype.card M := by
  constructor
  · rintro ⟨code, hexact⟩
    exact exactOn_card_le answer hsep code s hexact
  · exact exists_exactOn_of_card_le answer s

/-- All worlds on which the actual code answers every query correctly. -/
noncomputable def successSet [Fintype W] (answer : W → Q → A)
    (code : QueryCode W Q A M) : Finset W := by
  classical
  exact Finset.univ.filter (fun w => ∀ q, code.decode (code.encode w) q = answer w q)

@[simp] theorem mem_successSet [Fintype W] (answer : W → Q → A)
    (code : QueryCode W Q A M) (w : W) :
    w ∈ successSet answer code ↔ ∀ q, code.decode (code.encode w) q = answer w q := by
  classical
  simp [successSet]

/-- Every subset that fills the available memory can be exactly the success
set of an observer attaining the universal cardinality upper bound. Thus a
uniform-world success objective cannot distinguish such subsets by semantics. -/
theorem arbitrary_saturated_successSet [Fintype W] [Fintype M]
    [Nonempty M] [Nonempty A] (answer : W → Q → A)
    (hsep : Function.Injective answer) (s : Finset W)
    (hcard : s.card = Fintype.card M) :
    ∃ code : QueryCode W Q A M, successSet answer code = s := by
  classical
  obtain ⟨code, hexact⟩ := exists_exactOn_of_card_le answer s hcard.le
  refine ⟨code, ?_⟩
  have hsub : s ⊆ successSet answer code := by
    intro w hw
    exact (mem_successSet answer code w).mpr (hexact w hw)
  have hbound : (successSet answer code).card ≤ Fintype.card M :=
    exactOn_card_le answer hsep code (successSet answer code)
      (fun w hw => (mem_successSet answer code w).mp hw)
  exact (Finset.eq_of_subset_of_card_le hsub (hcard ▸ hbound)).symm

/-- Specialization to a literal B-bit memory, with arbitrary queries and
arbitrary nonlinear encoding and decoding functions. -/
theorem exactOn_bits_bound (B : ℕ) (answer : W → Q → A)
    (hsep : Function.Injective answer) (code : QueryCode W Q A (Fin B → Bool))
    (s : Finset W) (hexact : ExactOn answer code s) : s.card ≤ 2 ^ B := by
  simpa using exactOn_card_le answer hsep code s hexact

end TongWorld.CompressionObstruction
