import TongWorld.RandomAccessProtocol

/-! # Sampling every box in the recursive random-access protocol
The sample space has one independent error bit for every internal node. The
decoding-success event is summed over that full space, including unused boxes.
-/
namespace TongWorld.RandomAccessProtocol
open scoped BigOperators

def NoiseNode : ℕ → Type
  | 0 => Empty
  | n+1 => Unit ⊕ (NoiseNode n ⊕ NoiseNode n)

instance noiseNodeFintype (n : ℕ) : Fintype (NoiseNode n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Unit ⊕ (NoiseNode n ⊕ NoiseNode n)))

noncomputable instance noiseNodeDecidableEq (n : ℕ) : DecidableEq (NoiseNode n) :=
  Classical.decEq _

def resample : {n : ℕ} → Tree n → (NoiseNode n → Bool) → Tree n
  | _, .leaf b, _ => .leaf b
  | _, .branch l r a _, e => .branch
      (resample l (fun i => e (.inr (.inl i))))
      (resample r (fun i => e (.inr (.inr i)))) a (e (.inl ()))

def pathNode : {n : ℕ} → (Fin n → Bool) → Fin n → NoiseNode n
  | 0, _, i => Fin.elim0 i
  | _+1, y, i => Fin.cases (.inl ()) (fun j =>
      if y 0 then .inr (.inr (pathNode (fun k => y k.succ) j))
      else .inr (.inl (pathNode (fun k => y k.succ) j))) i

theorem pathNode_injective (n : ℕ) (y : Fin n → Bool) :
    Function.Injective (pathNode y) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i j h
    revert h
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro _; rfl
      · cases hy : y 0 <;> simp [pathNode, hy]
    · refine Fin.cases ?_ (fun j => ?_) j
      · cases hy : y 0 <;> simp [pathNode, hy]
      · cases hy : y 0
        · simp only [pathNode, Fin.cases_succ, hy, Bool.false_eq_true, if_false]
          intro h
          exact congrArg Fin.succ (ih (fun k => y k.succ) (Sum.inl.inj (Sum.inr.inj h)))
        · simp only [pathNode, Fin.cases_succ, hy, if_true]
          intro h
          exact congrArg Fin.succ (ih (fun k => y k.succ) (Sum.inr.inj (Sum.inr.inj h)))

theorem resample_selected {n : ℕ} (t : Tree n) (e : NoiseNode n → Bool)
    (y : Fin n → Bool) : selected (resample t e) y = selected t y := by
  induction t with
  | leaf b => rfl
  | branch l r a err ihl ihr =>
    cases hy : y 0 <;> simp [resample, selected, hy, ihl, ihr]

theorem resample_errors {n : ℕ} (t : Tree n) (e : NoiseNode n → Bool)
    (y : Fin n → Bool) (i : Fin n) : errors (resample t e) y i = e (pathNode y i) := by
  induction t with
  | leaf b => exact Fin.elim0 i
  | branch l r a err ihl ihr =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · cases hy : y 0 <;> simp [resample, errors, pathNode, hy, ihl, ihr]

noncomputable def productNoise {I : Type*} [Fintype I] (E : ℝ) (e : I → Bool) : ℝ :=
  ∏ i, errorWeight E (e i)

theorem productNoise_nonnegative {I : Type*} [Fintype I]
    (E : ℝ) (hE : |E| ≤ 1) (e : I → Bool) : 0 ≤ productNoise E e := by
  apply Finset.prod_nonneg
  intro i hi
  rcases abs_le.mp hE with ⟨hl, hu⟩
  cases e i <;> simp [errorWeight, sign] <;> linarith

theorem productNoise_normalized {I : Type*} [Fintype I] [DecidableEq I] (E : ℝ) :
    (∑ e : I → Bool, productNoise E e) = 1 := by
  simp only [productNoise]
  rw [← Fintype.prod_sum (fun (_ : I) (b : Bool) => errorWeight E b)]
  have h : (∑ b : Bool, errorWeight E b) = 1 := by
    simp [errorWeight, sign, Fintype.sum_bool]; ring
  simp_rw [h]
  simp

theorem productNoise_selected_bias {I : Type*} [Fintype I] [DecidableEq I]
    (E : ℝ) (s : Finset I) :
    (∑ e : I → Bool, (∏ i ∈ s, sign (e i)) * productNoise E e) = E ^ s.card := by
  have hf (e : I → Bool) :
      (∏ i ∈ s, sign (e i)) * productNoise E e =
        ∏ i, (if i ∈ s then sign (e i) else 1) * errorWeight E (e i) := by
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem]
    rfl
  simp_rw [hf]
  rw [← Fintype.prod_sum (fun (i : I) (b : Bool) =>
    (if i ∈ s then sign b else 1) * errorWeight E b)]
  have h (i : I) : (∑ b : Bool, (if i ∈ s then sign b else 1) * errorWeight E b) =
      if i ∈ s then E else 1 := by
    by_cases hi : i ∈ s <;> simp [hi, errorWeight, sign, Fintype.sum_bool] <;> ring
  simp_rw [h]
  rw [Fintype.prod_ite_mem]
  simp

/-- All nodes are sampled independently. The actual recursive decoding event
has success probability (1+E^n)/2 after unused noise is marginalized. -/
theorem sampled_recursive_success (n : ℕ) (t : Tree n) (y : Fin n → Bool) (E : ℝ) :
    (∑ e : NoiseNode n → Bool,
      if decode (resample t e) y (message (resample t e)) = selected t y
      then productNoise E e else 0) = (1+E^n)/2 := by
  classical
  let s : Finset (NoiseNode n) := Finset.univ.image (pathNode y)
  have hcard : s.card = n := by
    simpa [s] using Finset.card_image_of_injective Finset.univ (pathNode_injective n y)
  have hsign (e : NoiseNode n → Bool) :
      sign (parity (errors (resample t e) y)) = ∏ i ∈ s, sign (e i) := by
    rw [parity_sign]
    simp only [resample_errors]
    dsimp [s]
    rw [Finset.prod_image]
    exact fun _ _ _ _ h => pathNode_injective n y h
  have he (e : NoiseNode n → Bool) :
      (if decode (resample t e) y (message (resample t e)) = selected t y
       then productNoise E e else 0) =
        (productNoise E e + (∏ i ∈ s, sign (e i))*productNoise E e)/2 := by
    simp only [← resample_selected t e y, recursive_protocol_correct_iff]
    rw [← hsign]
    cases parity (errors (resample t e) y) <;> simp [sign]
  simp_rw [he]
  rw [← Finset.sum_div, Finset.sum_add_distrib, productNoise_normalized,
    productNoise_selected_bias, hcard]

end TongWorld.RandomAccessProtocol
