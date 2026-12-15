import TongWorld.AxesMinor
import TongWorld.AxesPivots
import TongWorld.AxesValue
import Mathlib.Data.Fin.VecNotation

/-! # A nonsingular square Koszul minor over the residue field -/

namespace TongWorld.ArithmeticCuts

variable {n R : ℕ} {K : Type*} [Field K]

/-- Put the two chosen slices after the constant slice. In the other
two modes take the initial segment and then the low and high blocks.
The high vectors need not be basis vectors. -/
theorem axes_field (hn : 2*R ≤ n) (A B : Fin n → Fin n → Fin n → K)
    (he : ∀ i j k, A i j k + B i j k = if i.val+j.val+k.val=n-1 then 1 else 0)
    (hc : AxesChoice R A) :
    ∃ t : ℕ, 0 < t ∧ t < R ∧ ∃ X Y Z : AxesModes (n-t) t → Fin n → K,
      (axesTable (axesChange B X Y Z)).det ≠ 0 := by
  classical
  obtain ⟨t,q,ht,htR,hq,hq',⟨f,hf,hf'⟩,⟨g,hg,hg'⟩,hYZ⟩ := hc
  choose y hy hy' using fun i => (hYZ i).1
  choose z hz hz' using fun i => (hYZ i).2
  let e := fun (a : ℕ) (i : Fin n) => if i.val = a then (1 : K) else 0
  have hvec (a : ℕ) (ha : a < n) : AxesLead (e a) a := by
    refine ⟨⟨⟨a,ha⟩,rfl,by simp [e]⟩,fun i hi => ?_⟩
    exact if_neg (ne_of_lt hi)
  let X : AxesModes (n-t) t → Fin n → K := Sum.elim ![e 0,f,g] (fun _ => 0)
  let other (v : Fin t → Fin n → K) : AxesModes (n-t) t → Fin n → K :=
    Sum.elim (fun _ => 0) (Sum.elim (fun i => e i.val) (Sum.elim (fun i => e i.val) v))
  refine ⟨t,ht,htR,X,other y,other z,?_⟩
  unfold axesTable
  refine axes_minor_unit (r := n-q) (s := q) (by omega) (by omega) (by omega)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j
    have h := axes_value_lead he (axes_kill_first hf') hf
      (hvec i.val (by omega)) (hvec j.val (by omega))
    exact ⟨fun hp => h.1 (by omega), fun hp => h.2 (by omega)⟩
  · intro i j
    have h := axes_value_lead he (axes_kill_first hg') hg
      (hvec i.val (by omega)) (hvec j.val (by omega))
    exact ⟨fun hp => h.1 (by omega), fun hp => h.2 (by omega)⟩
  · intro i j
    have h := axes_value_lead he (axes_kill_first hg') hg
      (hvec i.val (by omega)) (hvec j.val (by omega))
    exact ⟨fun hp => h.1 (by omega), fun hp => h.2 (by omega)⟩
  · intro i j
    have h := axes_value_lead he (axes_kill_third (hz' j)) (hvec 0 (by omega))
      (hvec i.val (by omega)) (hz j)
    exact ⟨fun hp => h.1 (by omega), fun hp => h.2 (by omega)⟩
  · intro i j
    have h := axes_value_lead he (axes_kill_second (hy' i)) (hvec 0 (by omega))
      (hy i) (hvec j.val (by omega))
    exact ⟨fun hp => h.1 (by omega), fun hp => h.2 (by omega)⟩
  · intro i j
    exact (axes_value_lead he (axes_kill_first hg') hg
      (hvec i.val (by omega)) (hz j)).2 (by omega)
  · intro i j
    exact (axes_value_lead he (axes_kill_first hg') hg
      (hy i) (hvec j.val (by omega))).2 (by omega)

end TongWorld.ArithmeticCuts
