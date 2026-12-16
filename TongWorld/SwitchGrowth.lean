import TongWorld.SwitchMatrix
import TongWorld.SwitchTree7
import TongWorld.SwitchTree8
import TongWorld.SwitchTree9
import TongWorld.DuoTenGrowth

/-! # A numerator of twenty-three from twelve-dimensional kernels -/

namespace TongWorld.ArithmeticCuts
open Pencil Pencil.Duo
variable {n p e R d m M r : ℕ} [NeZero n]

theorem switch_test (K : Type*) [Field K] (hn : n=R+12) (hr : R=d+11) :
    DuoTest n R (n-d) K :=
  rotating_test (by omega) (by omega) (rotated_eleven hn hr
    (verified_choice Q7.switch_7_checked (by decide) (by decide))
    (verified_choice Q8.switch_8_checked (by decide) (by decide))
    (verified_choice Q9.switch_9_checked (by decide) (by decide)))

theorem switch_lower (hp : p.Prime) (hn : n=p^e) (hr : 11 ≤ R) (hk : n=R+12) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^23 := by
  letI : Fact p.Prime := ⟨hp⟩
  have ht : DuoTest n R (n-(R-11)) (ZMod p) := switch_test (d:=R-11) (ZMod p) hk (by omega)
  rw [show n-(R-11) = 23 by omega] at ht
  exact duo_lower hn (by omega) (by decide) ht

theorem twenty_three_unit (hm : 2 ≤ m) (hd : 23 ∣ m) (hM : 0 < M)
    (hL : 23 ∣ M) (hu : ¬ 23 ∣ r) : ClassGrowth 23 m 11 M r 23 := by
  obtain ⟨C,hC,h⟩ := switch_lower (n:=23) (R:=11) (by decide : Nat.Prime 23)
    (pow_one _).symm le_rfl rfl
  exact koszul_class_of_bounds hm hd hM hL hu (by decide) ⟨C,hC,h⟩
    (block_class_upper hm (by decide) (by decide) hM r)

end TongWorld.ArithmeticCuts
