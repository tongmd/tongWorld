import TongWorld.ResidueModes
import TongWorld.ResidueTensor
import TongWorld.RecurrenceTensor

/-! # A common integral lift for two pieces of an odd top coefficient -/

namespace TongWorld.ArithmeticCuts

private theorem digit_top {I : Type*} {M s : ℕ} (hM : 0 < M) (hs : 0 < s)
    (f : I → ℕ) :
    ResidueCP M s (fun i j k => if f i + f j + f k = s-1 then 1 else 0) := by
  let F (k : ℕ) : ℤ := if k = s-1 then 1 else 0
  refine recurrence_cp hs hM (fun _ => 0) F ?_ f f f
  intro k
  simp [F,show k+s ≠ s-1 by omega]

private def digitPair {I : Type*} [DecidableEq I] (a b : I) (t : ℤ) (x : I) :=
  (if x = a then 1 else 0) + (if x = b then t else 0)

private theorem digit_eval {I : Type*} [DecidableEq I] [Fintype I]
    (a b : I) (t : ℤ) (f : I → ℤ) :
    ∑ x, digitPair a b t x * f x = f a + t * f b := by
  simp [digitPair,add_mul,ite_mul,Finset.sum_add_distrib]

private theorem digit_expand {I J : Type*} [Fintype I] (T : I → I → I → ℤ) (A : J → I → ℤ)
    (x y z : J) :
    modeChange T A A A x y z = ∑ i, A x i * ∑ j, A y j * ∑ k, A z k * T i j k := by
  simp only [modeChange,Finset.mul_sum,mul_assoc]

variable {n r : ℕ}

private def digitTable (r : ℕ) (x y z : Fin n × Fin 2) : ℤ :=
  topSum 1 x.2 y.2 z.2 * topSum (r-1) x.1 y.1 z.1

private def digitHigh (r : ℕ) (x : Fin n) : Fin n × Fin 2 :=
  if r < x.val then (⟨x.val-(r+1),by omega⟩,1) else (x,0)

private def digitA (r : ℕ) (x : Fin n) (v : Fin n × Fin 2) : ℤ :=
  if v = digitHigh r x then 1 else 0

private theorem digit_A (hr : 0 < r) (hn : n = 2*r+1) (x y z : Fin n) :
    modeChange (digitTable r) (digitA r) (digitA r) (digitA r) x y z =
      if x.val ≤ r ∧ y.val ≤ r ∧ z.val ≤ r then 0 else topSum (n-1) x y z := by
  rw [digit_expand]
  simp only [digitA,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [digitTable,digitHigh,topSum]
  split_ifs <;> simp only [Fin.val_zero,Fin.val_one,one_mul,zero_mul,not_true_eq_false] at * <;> omega

private def digitB (hn : n = 2*r+1) (x : Fin n) : Fin n × Fin 2 → ℤ :=
  if x.val ≤ r then
    digitPair (⟨r-x.val,by omega⟩,0) (⟨r-x.val-1,by omega⟩,1) (↑(r-x.val:ℕ):ℤ)
  else fun _ => 0

private theorem digit_low (hr : 0 < r) (a b c : ℕ) :
    (if a+b+(c-1) = r-1 then (c:ℤ) else 0) +
    (if a+(b-1)+c = r-1 then (b:ℤ) else 0) +
    (if a-1+b+c = r-1 then (a:ℤ) else 0) =
      (if a+b+c = r then (r:ℤ) else 0) := by
  split_ifs <;> omega

private theorem digit_B (hr : 0 < r) (hn : n = 2*r+1) (x y z : Fin n) :
    modeChange (digitTable r) (digitB hn) (digitB hn) (digitB hn) x y z =
      if x.val ≤ r ∧ y.val ≤ r ∧ z.val ≤ r then (r:ℤ)*topSum (n-1) x y z else 0 := by
  rw [digit_expand]
  by_cases hx : x.val ≤ r
  · by_cases hy : y.val ≤ r
    · by_cases hz : z.val ≤ r
      · simp only [digitB,hx,hy,hz,if_true,and_self,digit_eval]
        norm_num [digitTable,topSum]
        rw [digit_low hr]
        split_ifs <;> omega
      · simp [digitB,hz]
    · simp [digitB,hy]
  · simp [digitB,hx]

theorem residue_digit {n r : ℕ} (hr : 0 < r) (hn : n = 2*r+1) :
    ∃ (I : Type) (_ : Fintype I) (T : I → I → I → ℤ) (A B : Fin n → I → ℤ),
      (∀ M : ℕ, 0 < M → ResidueCP M (2*r) T) ∧
      ∀ i j k, (r:ℤ) * topSum (n:=n) (n-1) i j k =
        (r:ℤ) * modeChange T A A A i j k + modeChange T B B B i j k := by
  refine ⟨Fin n × Fin 2,inferInstance,digitTable r,digitA r,digitB hn,?_,?_⟩
  · intro M hM
    exact residue_cp_mul (digit_top hM (by decide : 0 < 2) fun i : Fin n × Fin 2 => i.2.val)
      (digit_top hM hr fun i : Fin n × Fin 2 => i.1.val)
  intro i j k
  rw [digit_A hr hn,digit_B hr hn]
  split <;> simp

end TongWorld.ArithmeticCuts
