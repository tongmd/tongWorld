import Selection.OneBit

/-! The sample space is the ordered stream of fresh answers. Queries may
depend on previous answers. The names of sites are immaterial to the sum.
A(w) integrates over all seed values on the branch with answer word w. -/
open Finset
noncomputable section
namespace Selection

def total : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => total n (fun w => f (false::w)) + total n (fun w => f (true::w))

lemma total_le (n : ℕ) {f g : List Bool → ℝ} (h : ∀ w, w.length = n → f w ≤ g w) :
    total n f ≤ total n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [total,total]
    exact add_le_add (ih fun w hw => h _ (by simp [hw])) (ih fun w hw => h _ (by simp [hw]))

lemma total_eq (n : ℕ) {f g : List Bool → ℝ} (h : ∀ w, w.length = n → f w = g w) :
    total n f = total n g :=
  le_antisymm (total_le n fun w hw => (h w hw).le) (total_le n fun w hw => (h w hw).ge)

lemma total_add (n : ℕ) (f g : List Bool → ℝ) :
    total n (fun w => f w + g w) = total n f + total n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [total, ih]; ring

lemma total_zero (n : ℕ) : total n (fun _ => 0) = 0 := by
  induction n <;> simp_all [total]

lemma total_flip (n : ℕ) (f : List Bool → ℝ) :
    total n (fun w => f (w.map Bool.not)) = total n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [total, List.map_cons, Bool.not_false, Bool.not_true]
    rw [add_comm]
    exact congrArg₂ (· + ·) (ih (fun w => f (false::w))) (ih (fun w => f (true::w)))

lemma count_ball (n t : ℕ) : total n (fun w => if errors w < t then 1 else 0) = H n t := by
  induction n generalizing t with
  | zero =>
    cases t with
    | zero => simp [total]
    | succ t =>
      have h : H 0 (t+1) = 1 := by
        induction t with
        | zero => simp [H_step]
        | succ t ih => simp [H_step 0 (t+1), ih]
      simp [h,total,errors]
  | succ n ih =>
    cases t with
    | zero => simp [total_zero]
    | succ t =>
      rw [total,split_ball]
      simp only [errors, Bool.toNat_false, zero_add, Bool.toNat_true, Nat.add_comm 1,
        Nat.succ_lt_succ_iff, ih]

lemma error_count (w : List Bool) : errors w + errors (w.map Bool.not) = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [errors] <;> omega

theorem acceptance (n r : ℕ) (hr : 2*r < n) :
    total n (fun w => if errors w ≤ r ∨ errors (w.map Bool.not) ≤ r then 1 else 0) / 2^n =
    ballProb n r := by
  let f := fun w => if errors w < r+1 then (1:ℝ) else 0
  have h : total n (fun w => if errors w ≤ r ∨ errors (w.map Bool.not) ≤ r then 1 else 0) =
      total n (fun w => f w + f (w.map Bool.not)) := by
    apply total_eq
    intro w hw
    have := error_count w
    unfold f
    split_ifs <;> first | norm_num1; done | omega
  rw [h,total_add,total_flip n f]
  unfold f ballProb
  rw [count_ball,two_mul]

lemma count_type (k j : ℕ) : total k (fun w => if errors w = j then 1 else 0) = k.choose j := by
  have h : total k (fun w => if errors w < j+1 then 1 else 0) =
      total k (fun w => (if errors w < j then 1 else 0) + (if errors w = j then 1 else 0)) := by
    apply total_eq
    intro w _
    split_ifs <;> first | norm_num1; done | omega
  rw [total_add,count_ball,count_ball,H_step] at h
  exact (add_left_cancel h).symm

def transcript (k : ℕ) (A : List Bool → ℝ) (j : ℕ) :=
  total k (fun w => if errors w = j then A w else 0) / 2^k

theorem admissible (k : ℕ) (A : List Bool → ℝ)
    (h : ∀ w, w.length = k → 0 ≤ A w ∧ A w ≤ 1) : Allowed k (transcript k A) := by
  intro j _
  unfold transcript weight
  rw [← count_type]
  constructor
  · apply div_nonneg _ (by positivity)
    nth_rw 1 [← total_zero k]
    apply total_le
    intro w hw
    split <;> first | exact (h w hw).1 | exact le_rfl
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply total_le
    intro w hw
    split <;> first | exact (h w hw).2 | exact le_rfl

lemma group_total (n k : ℕ) (A : List Bool → ℝ) (f : ℕ → ℝ)
    (h : ∀ w, w.length = n → f (errors w) = ∑ j ∈ range (k+1),
      f j * (if errors w = j then (1:ℝ) else 0)) :
    total n (fun w => f (errors w) * A w) =
    ∑ j ∈ range (k+1), f j * total n (fun w => if errors w = j then A w else 0) := by
  have aux (m : ℕ) (g : ℕ → List Bool → ℝ) :
      total m (fun w => ∑ j ∈ range (k+1), f j * g j w) =
      ∑ j ∈ range (k+1), f j * total m (g j) := by
    induction m generalizing g with
    | zero => rfl
    | succ m ih =>
      simp only [total,mul_add,sum_add_distrib]
      exact congrArg₂ (· + ·) (ih fun j w => g j (false::w)) (ih fun j w => g j (true::w))
  rw [← aux n (fun j w => if errors w = j then A w else 0)]
  apply total_eq
  intro w hw
  rw [h w hw,sum_mul]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem transcript_identity (k : ℕ) (A : List Bool → ℝ) (f : ℕ → ℝ) :
    total k (fun w => f (errors w) * A w) / 2^k =
      ∑ j ∈ range (k+1), f j * transcript k A j := by
  rw [group_total k k A f]
  · simp only [transcript, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  intro w hw
  have h : errors w ∈ range (k+1) := mem_range.mpr (by have := error_count w; omega)
  simp [mul_ite,h]

/-- The cut really is generated by a single fractional decision at ties. -/
def decision (k : ℕ) (t θ : ℝ) (w : List Bool) :=
  if score k (errors w) > t then 1 else if score k (errors w) = t then θ else 0

lemma realize (k : ℕ) (t θ : ℝ) :
    transcript k (decision k t θ) = cut k t θ := by
  have aux (n : ℕ) (f : List Bool → ℝ) (c : ℝ) :
      total n (fun w => c * f w) = c * total n f := by
    induction n generalizing f with
    | zero => rfl
    | succ n ih => simp only [total,ih,mul_add]
  funext j
  let c : ℝ := if score k j > t then 1 else if score k j = t then θ else 0
  have he : total k (fun w => if errors w = j then decision k t θ w else 0) =
      total k (fun w => c * (if errors w = j then 1 else 0)) := by
    apply total_eq
    intro w _
    by_cases h : errors w = j <;> simp [h,decision,c]
  unfold transcript
  rw [he,aux k (fun w => if errors w = j then 1 else 0),count_type]
  unfold c cut weight
  split_ifs <;> ring

theorem fixed_acceptance (k : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ t θ : ℝ, θ ∈ Set.Icc (0:ℝ) 1 ∧
      let u := transcript k (decision k t θ)
      mass k u = p ∧ moment k u - k*p ≤ (k:ℝ)*(k-1)*p ∧
      ∀ A : List Bool → ℝ, (∀ w, w.length = k → 0 ≤ A w ∧ A w ≤ 1) →
        mass k (transcript k A) = p → moment k (transcript k A) ≤ moment k u := by
  obtain ⟨t,θ,hθ,hu,he⟩ := threshold k p hp hp'
  refine ⟨t,θ,hθ,?_⟩
  rw [realize]
  exact ⟨he, by simpa [he] using cap hu,
    fun A h hm => optimal (admissible k A h) (hm.trans he.symm)⟩

theorem parameters {α c : ℝ} (ha : 0 < α) (hc : 0 < c) (hb : c ≤ α^2) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1/2 ∧ α^2 * (1-2*δ)^2 = c ∧ cost δ = price (c/α^2) := by
  have h : 0 < c/α^2 := by positivity
  have h1 := Real.sqrt_pos.mpr h
  have h2 := Real.sq_sqrt h.le
  have h3 := (div_le_one (by positivity : 0 < α^2)).mpr hb
  refine ⟨(1-Real.sqrt (c/α^2))/2,by nlinarith,by linarith,?_,rfl⟩
  rw [show 1-2*((1-Real.sqrt (c/α^2))/2) = Real.sqrt (c/α^2) by ring,
    h2, mul_div_cancel₀ _ (by positivity)]
