import TongWorld.FourFactorCRT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # A four-term combination lifted to a single product -/

namespace TongWorld.ArithmeticCuts

/-- Each of the four moduli keeps just its corresponding summand.
Lifting the three factors separately gives a common product on all triples. -/
theorem four_lift {I : Type*} (f : Fin 4 → I → ℤ) (m T : ℕ) (hm : m ∣ T) (ht : Even T)
    (c : ℤ) :
    let p := (T:ℤ)+1
    let q := 2*(T:ℤ)+1
    let r := 3*(T:ℤ)+1
    let X := fun (s : Fin 4) (i j k : I) => f s i*f s j*f s k
    ∃ a b w : I → ℤ, ∀ i j k, (m:ℤ)*(p*q*r) ∣
      c*((p*q*r)*X 0 i j k + (p-1)*q*r*X 1 i j k + p*(q-1)*r*X 2 i j k +
        p*q*(r-1)*X 3 i j k) - a i*b j*w k := by
  intro p q r X
  let M : Fin 4 → ℕ := ![m,T+1,2*T+1,3*T+1]
  let C : Fin 4 → ℤ := ![p*q*r,(p-1)*q*r,p*(q-1)*r,p*q*(r-1)]
  let H (i j k : I) := c*((p*q*r)*X 0 i j k + (p-1)*q*r*X 1 i j k +
    p*(q-1)*r*X 2 i j k + p*q*(r-1)*X 3 i j k)
  have hM (s : Fin 4) : (M s:ℤ) = ![(m:ℤ),p,q,r] s := by
    fin_cases s <;> norm_num [M,p,q,r]
  have hprod : (∏ s, (M s:ℤ)) = (m:ℤ)*(p*q*r) := by
    rw [Fin.prod_univ_four,hM,hM,hM,hM]
    change (m:ℤ)*p*q*r = _
    ring
  rw [← hprod]
  refine four_factor_crt H (fun s i => c*C s*f s i) f f M (four_grid_coprime hm ht) ?_
  intro s i j k
  rw [hM,Int.modEq_iff_dvd]
  fin_cases s
  · obtain ⟨t,ht'⟩ := hm
    refine ⟨-c*t*(q*r*X 1 i j k + 2*p*r*X 2 i j k + 3*p*q*X 3 i j k),?_⟩
    change c*(p*q*r)*f 0 i*f 0 j*f 0 k - H i j k = (m:ℤ)*_
    unfold H X p q r
    rw [ht',Nat.cast_mul]
    ring
  · refine ⟨-c*(q*r*X 0 i j k + (q-1)*r*X 2 i j k + q*(r-1)*X 3 i j k),?_⟩
    change c*((p-1)*q*r)*f 1 i*f 1 j*f 1 k - H i j k = p*_
    unfold H X
    ring
  · refine ⟨-c*(p*r*X 0 i j k + (p-1)*r*X 1 i j k + p*(r-1)*X 3 i j k),?_⟩
    change c*(p*(q-1)*r)*f 2 i*f 2 j*f 2 k - H i j k = q*_
    unfold H X
    ring
  · refine ⟨-c*(p*q*X 0 i j k + (p-1)*q*X 1 i j k + p*(q-1)*X 2 i j k),?_⟩
    change c*(p*q*(r-1))*f 3 i*f 3 j*f 3 k - H i j k = r*_
    unfold H X
    ring

end TongWorld.ArithmeticCuts
