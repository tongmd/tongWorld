import TongWorld.WeightAdapt
import TongWorld.PolyMix

/-! # Detecting a minor on the lowest weighted coefficient -/

namespace TongWorld.ArithmeticCuts.TriCut
open Finset Polynomial

variable {n s d : ℕ} {K : Type*} [Field K]
variable {A B : Table n K} {m : ℕ × ℕ × ℕ} {a b c : Fin n → ℕ}

private noncomputable def weighted (w : Fin n → ℕ) (U : Rows n K) : Rows n K[X] :=
  fun i j => X^(w i) * C (U i j)

private theorem weighted_mix (U V W : Rows n K) (i j k : Fin n) :
    mix (change C B) (weighted a U) (weighted b V) (weighted c W) i j k =
      X^(a i+b j+c k) * C (mix B U V W i j k) := by
  simp only [mix,change,weighted,pow_add,map_sum,map_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Normalize every marked basis vector to leading coefficient one.
All transformed entries are divisible by the common power X^d. The
constant coefficient after division gives the explicit initial tensor. -/
theorem weight_detect (h : Splits A B)
    (hu : Uses m (orders A) (orders (turn A)) (orders (turn (turn A))))
    (hok : DropOK m a b c d) (ht : Detected s (initial K a b c d)) :
    PolyDetected s B := by
  obtain ⟨U,V,W,he⟩ := weight_adapt h hu hok
  let Q : Table n K[X] := fun i j k => X^(a i+b j+c k-d) * C (mix B U V W i j k)
  have hm : mix (change C B) (weighted a U) (weighted b V) (weighted c W) = (X^d : K[X]) • Q := by
    funext i j k
    rw [weighted_mix]
    simp only [Q,Pi.smul_apply,smul_eq_mul]
    by_cases hle : d ≤ a i+b j+c k
    · rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hle]
    have hlt := (not_le.mp hle).le
    have hne : i.val+j.val+k.val+1 ≠ n :=
      fun h' => hle ((hok i j k hlt).2.2 h').ge
    simp [he i j k hlt,hne]
  apply poly_of_initial hm
  have hc : change (evalRingHom 0) Q = initial K a b c d := by
    funext i j k
    by_cases hle : a i+b j+c k ≤ d
    · have hiff : a i+b j+c k = d ∧ i.val+j.val+k.val+1=n ↔ i.val+j.val+k.val+1=n :=
        ⟨And.right,fun h' => ⟨(hok i j k hle).2.2 h',h'⟩⟩
      simp [change,Q,he i j k hle,initial,hiff,Nat.sub_eq_zero_of_le hle]
    have hne : a i+b j+c k ≠ d := fun h' => hle h'.le
    have hp : a i+b j+c k - d ≠ 0 := by omega
    simp [change,Q,initial,hne,zero_pow hp]
  rwa [hc]

end TongWorld.ArithmeticCuts.TriCut
