import TongWorld.InformationBounds

/-! # A finite recursive random-access protocol and its actual success law
Independent isotropic box errors have an explicit normalized product law.
The success calculation sums that law over the actual parity event.
-/
namespace TongWorld
namespace RandomAccessProtocol
open scoped BigOperators

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (Bool.xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

def parity : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _+1, b => Bool.xor (b 0) (parity (fun i => b i.succ))

theorem parity_sign (n : ℕ) (b : Fin n → Bool) :
    sign (parity b) = ∏ i, sign (b i) := by
  induction n with
  | zero => simp [parity, sign]
  | succ n ih => rw [parity, sign_xor, ih, Fin.prod_univ_succ]

noncomputable def errorWeight (E : ℝ) (b : Bool) : ℝ := (1 + E * sign b) / 2
noncomputable def noiseLaw {n : ℕ} (E : ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ i, errorWeight E (b i)

noncomputable def boxLaw (E : ℝ) (x y a b : Bool) : ℝ :=
  (1 + E * sign (Bool.xor (Bool.xor a b) (Bool.and x y))) / 4

/-- Both actual marginals are uniform and independent of the remote input. -/
theorem boxLaw_marginals (E : ℝ) (x y a b : Bool) :
    (∑ b' : Bool, boxLaw E x y a b') = 1/2 ∧
      (∑ a' : Bool, boxLaw E x y a' b) = 1/2 := by
  cases x <;> cases y <;> cases a <;> cases b <;>
    constructor <;> norm_num [boxLaw, sign, Fintype.sum_bool] <;> ring

theorem boxLaw_nonnegative (E : ℝ) (hE : |E| ≤ 1) (x y a b : Bool) :
    0 ≤ boxLaw E x y a b := by
  rcases abs_le.mp hE with ⟨hl,hu⟩
  unfold boxLaw
  cases Bool.xor (Bool.xor a b) (Bool.and x y) <;> simp [sign] <;> linarith

theorem boxLaw_normalized (E : ℝ) (x y : Bool) :
    (∑ a : Bool, ∑ b : Bool, boxLaw E x y a b) = 1 := by
  simp_rw [(boxLaw_marginals E x y _ false).1]
  norm_num

theorem boxLaw_success (E : ℝ) (x y : Bool) :
    (∑ a : Bool, ∑ b : Bool,
      if Bool.xor a b = Bool.and x y then boxLaw E x y a b else 0) = (1+E)/2 := by
  cases x <;> cases y <;> norm_num [boxLaw, sign, Fintype.sum_bool] <;> ring

/-- The actual four equally likely input pairs yield at most three successes
for every deterministic pair of local response functions. -/
theorem deterministic_local_success_bound : ∀ A B : Bool → Bool,
    (∑ x : Bool, ∑ y : Bool,
      if Bool.xor (A x) (B y) = Bool.and x y then (1 : ℕ) else 0) ≤ 3 := by
  decide

theorem noiseLaw_nonnegative (n : ℕ) (E : ℝ) (hE : |E| ≤ 1)
    (b : Fin n → Bool) : 0 ≤ noiseLaw E b := by
  apply Finset.prod_nonneg
  intro i hi
  rcases abs_le.mp hE with ⟨hl,hu⟩
  cases b i <;> simp [errorWeight, sign] <;> linarith

theorem noiseLaw_normalized (n : ℕ) (E : ℝ) :
    (∑ b : Fin n → Bool, noiseLaw E b) = 1 := by
  simp only [noiseLaw]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => errorWeight E b)]
  have h : (∑ b : Bool, errorWeight E b) = 1 := by
    simp [errorWeight, sign, Fintype.sum_bool]
    ring
  simp_rw [h]
  simp

theorem parity_bias (n : ℕ) (E : ℝ) :
    (∑ b : Fin n → Bool, sign (parity b) * noiseLaw E b) = E ^ n := by
  simp_rw [parity_sign, noiseLaw, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => sign b * errorWeight E b)]
  have h : (∑ b : Bool, sign b * errorWeight E b) = E := by
    simp [errorWeight, sign, Fintype.sum_bool]
    ring
  simp_rw [h]
  simp

/-- The success probability is the mass of an actual event in the independent
noise sample space. Nonnegativity requires |E|≤1; this algebraic identity also
holds for signed weights. -/
theorem independent_parity_success (n : ℕ) (E : ℝ) :
    (∑ b : Fin n → Bool, if parity b = false then noiseLaw E b else 0) =
      (1 + E ^ n) / 2 := by
  have he (b : Fin n → Bool) :
      (if parity b = false then noiseLaw E b else 0) =
        (noiseLaw E b + sign (parity b) * noiseLaw E b) / 2 := by
    cases parity b <;> simp [sign]
  simp_rw [he]
  rw [← Finset.sum_div, Finset.sum_add_distrib, noiseLaw_normalized, parity_bias]

/-- Each internal node contains one box's Alice output and error bit. -/
inductive Tree : ℕ → Type
  | leaf (bit : Bool) : Tree 0
  | branch {n : ℕ} (left right : Tree n) (alice error : Bool) : Tree (n+1)

def message : {n : ℕ} → Tree n → Bool
  | _, .leaf b => b
  | _, .branch l _ a _ => Bool.xor (message l) a

def selected : {n : ℕ} → Tree n → (Fin n → Bool) → Bool
  | _, .leaf b, _ => b
  | _, .branch l r _ _, y =>
    selected (if y 0 then r else l) (fun i => y i.succ)

def errors : {n : ℕ} → Tree n → (Fin n → Bool) → (Fin n → Bool)
  | _, .leaf _, _ => Fin.elim0
  | _, .branch l r _ e, y =>
    Fin.cons e (errors (if y 0 then r else l) (fun i => y i.succ))

def decode : {n : ℕ} → Tree n → (Fin n → Bool) → Bool → Bool
  | _, .leaf _, _, m => m
  | _, .branch l r a e, y, m =>
    let bob := Bool.xor (Bool.xor a (Bool.and (Bool.xor (message l) (message r)) (y 0))) e
    decode (if y 0 then r else l) (fun i => y i.succ) (Bool.xor m bob)

theorem decode_error {n : ℕ} (t : Tree n) (y : Fin n → Bool) (m : Bool) :
    decode t y m = Bool.xor (Bool.xor (selected t y) (parity (errors t y)))
      (Bool.xor m (message t)) := by
  induction t generalizing m with
  | leaf b => cases b <;> cases m <;> rfl
  | @branch n l r a e ihl ihr =>
    cases hy : y 0
    · simp only [decode, hy, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
        Bool.xor_false, selected, errors, parity, Fin.cons_zero, Fin.cons_succ, message]
      rw [ihl]
      generalize selected l (fun i => y i.succ) = v
      generalize parity (errors l (fun i => y i.succ)) = p
      generalize message l = q
      cases v <;> cases p <;> cases q <;> cases a <;> cases e <;> cases m <;> rfl
    · simp only [decode, hy, ↓reduceIte, Bool.and_true, selected, errors,
        parity, Fin.cons_zero, Fin.cons_succ, message]
      rw [ihr]
      generalize selected r (fun i => y i.succ) = v
      generalize parity (errors r (fun i => y i.succ)) = p
      generalize message l = q
      generalize message r = s
      cases v <;> cases p <;> cases q <;> cases s <;> cases a <;> cases e <;> cases m <;> rfl

/-- One transmitted root message recovers the selected one of 2^n leaves
exactly when the n errors along Bob's chosen path have even parity. -/
theorem recursive_protocol_correct_iff {n : ℕ} (t : Tree n) (y : Fin n → Bool) :
    decode t y (message t) = selected t y ↔ parity (errors t y) = false := by
  rw [decode_error]
  generalize selected t y = v
  generalize parity (errors t y) = p
  generalize message t = m
  cases v <;> cases p <;> cases m <;> decide

end RandomAccessProtocol
end TongWorld
