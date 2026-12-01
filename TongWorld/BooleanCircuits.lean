import Mathlib

/-! # Explicit Boolean circuits for every finite bit protocol
The construction uses only input wires, constants, AND, OR and NOT gates.
Its denotation is proved equal to the specified truth table. -/
namespace TongWorld

inductive BitCircuit (I : Type*)
  | input (i : I)
  | constant (b : Bool)
  | and (a b : BitCircuit I)
  | or (a b : BitCircuit I)
  | not (a : BitCircuit I)

namespace BitCircuit
def eval {I : Type*} (x : I → Bool) : BitCircuit I → Bool
  | .input i => x i
  | .constant b => b
  | .and a b => Bool.and (eval x a) (eval x b)
  | .or a b => Bool.or (eval x a) (eval x b)
  | .not a => Bool.not (eval x a)

def conjunction {I : Type*} : List (BitCircuit I) → BitCircuit I
  | [] => .constant true
  | c :: cs => .and c (conjunction cs)

def disjunction {I : Type*} : List (BitCircuit I) → BitCircuit I
  | [] => .constant false
  | c :: cs => .or c (disjunction cs)

theorem eval_conjunction {I : Type*} (x : I → Bool) (cs : List (BitCircuit I)) :
    eval x (conjunction cs) = true ↔ ∀ c ∈ cs, eval x c = true := by
  induction cs with
  | nil => simp [conjunction, eval]
  | cons c cs ih => simp [conjunction, eval, ih, Bool.and_eq_true]

theorem eval_disjunction {I : Type*} (x : I → Bool) (cs : List (BitCircuit I)) :
    eval x (disjunction cs) = true ↔ ∃ c ∈ cs, eval x c = true := by
  induction cs with
  | nil => simp [disjunction, eval]
  | cons c cs ih => simp [disjunction, eval, ih, Bool.or_eq_true]

noncomputable def rowCircuit {I : Type*} [Fintype I] (row : I → Bool) : BitCircuit I :=
  conjunction (Finset.univ.toList.map (fun i => if row i then .input i else .not (.input i)))

theorem rowCircuit_correct {I : Type*} [Fintype I] (row x : I → Bool) :
    eval x (rowCircuit row) = true ↔ x = row := by
  classical
  rw [rowCircuit, eval_conjunction]
  simp only [List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    funext i
    have hi := h i
    cases hr : row i <;> cases hx : x i <;> simp_all [eval]
  · rintro rfl i
    cases hr : x i <;> simp [hr, eval]

noncomputable def tableCircuit {I : Type*} [Fintype I]
    (f : (I → Bool) → Bool) : BitCircuit I := by
  classical
  exact disjunction ((Finset.univ.filter (fun row => f row = true)).toList.map rowCircuit)

/-- Every finite-input Boolean function is computed by a finite circuit of
the explicitly defined ordinary Boolean gates, including an empty input set. -/
theorem tableCircuit_correct {I : Type*} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : eval x (tableCircuit f) = f x := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [tableCircuit, eval_disjunction]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c,⟨row,hr,rfl⟩,hx⟩
    simpa [(rowCircuit_correct row x).mp hx] using hr
  · intro hx
    exact ⟨rowCircuit x,⟨x,hx,rfl⟩,(rowCircuit_correct x x).mpr rfl⟩

theorem finite_bit_protocol_circuits {I O : Type*} [Fintype I]
    (f : (I → Bool) → (O → Bool)) :
    ∃ C : O → BitCircuit I, ∀ x o, eval x (C o) = f x o :=
  ⟨fun o => tableCircuit (fun x => f x o), fun x o => tableCircuit_correct _ x⟩

end BitCircuit
end TongWorld
