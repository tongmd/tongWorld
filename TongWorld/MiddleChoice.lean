import TongWorld.MiddleSelect
import TongWorld.MiddleShift
import TongWorld.PencilCount

/-! # Two separate multipliers for the two target kernels -/

namespace TongWorld.ArithmeticCuts.Pencil

open Module TriCut

variable {n R d t : ℕ} {K : Type*} [Field K]

/-- The same source vector f is used for both targets. The multipliers
g and h may differ. Only the top t-d coordinates have to be reached. -/
def Choice (R d : ℕ) (A : Table n K) : Prop :=
  ∃ (t : ℕ) (f g h : V n K), t ≤ R ∧ f ∈ null A ∧ g ∈ null A ∧ h ∈ null A ∧
    AtOrder f t ∧ g ∈ tail n K t ∧ h ∈ tail n K t ∧
    Reaches (null (turn A)) f g (t-d) ∧ Reaches (null (turn (turn A))) f h (t-d)

private theorem empty_target (S : Submodule K (V n K)) (f : V n K) : Reaches S f 0 0 := by
  intro z hz
  have he : z = 0 := funext fun i => hz i (by omega)
  exact ⟨0,by simp,by simp [he]⟩

variable [Fintype K]

/-- A shift handles short top intervals and those missing at most one
order. Normalized dual counting handles all remaining intervals. -/
theorem choose_target_extended {X S : Submodule K (V n K)} {f : V n K}
    (hn : 2*R ≤ n+d) (hd : 3*R ≤ n+2*d+5) (ht : t ≤ R) (hf : AtOrder f t)
    (hx : n ≤ finrank K X + R) (hs : n ≤ finrank K S + R)
    (hx' : X ≤ tail n K t) (hs' : S ≤ tail n K t) (htie : PreferMissing X S t) :
    ∃ g ∈ X, Reaches S f g (t-d) := by
  by_cases hzero : t ≤ d
  · rw [Nat.sub_eq_zero_of_le hzero]
    exact ⟨0,X.zero_mem,empty_target S f⟩
  by_cases hsmall : (topMissing S (t-d)).card ≤ 1 ∨ t-d ≤ 2
  · exact shift_reaches_extended ht (by omega) (by omega) X S hf hx' hs'
      (by omega) (by omega) htie hsmall
  exact count_target_extended X S hx hs hx' hs' hf (by omega) (by omega) (by omega) (by omega)

theorem choose_target {X S : Submodule K (V n K)} {f : V n K}
    (hn : 2*R ≤ n) (hd : 3*R ≤ n+2*d+5) (ht : t ≤ R) (hf : AtOrder f t)
    (hx : n ≤ finrank K X + R) (hs : n ≤ finrank K S + R)
    (hx' : X ≤ tail n K t) (hs' : S ≤ tail n K t) (htie : PreferMissing X S t) :
    ∃ g ∈ X, Reaches S f g (t-d) :=
  choose_target_extended (by omega) hd ht hf hx hs hx' hs' htie

private theorem choose_preferred {A : Table n K} (hn : 2*R ≤ n+d) (hd : 3*R ≤ n+2*d+5)
    (h₁ : (flat A).rank ≤ R) (h₂ : (flat (turn A)).rank ≤ R)
    (h₃ : (flat (turn (turn A))).rank ≤ R) (ha : Preferred A) : Choice R d A := by
  obtain ⟨t,f,hf,ho,hx',hy',hz',hxy,hxz⟩ := ha
  have hdim (T : Table n K) (hr : (flat T).rank ≤ R) : n ≤ finrank K (null T) + R := by
    have := null_size T
    omega
  have hx := hdim _ h₁
  have htn : t ≤ n := by obtain ⟨i,rfl,_⟩ := ho.2; omega
  have ht : t ≤ R := by
    have hd' := Submodule.finrank_mono hx'
    rw [tail_rank _ htn] at hd'
    omega
  obtain ⟨g,hg,hy⟩ := choose_target_extended hn hd ht ho hx (hdim _ h₂) hx' hy' hxy
  obtain ⟨h,hh,hz⟩ := choose_target_extended hn hd ht ho hx (hdim _ h₃) hx' hz' hxz
  exact ⟨t,f,g,h,ht,hf,hg,hh,ho,hx' hg,hx' hh,hy,hz⟩

/-- In some cyclic ordering there is a source vector and a separate
multiplier for each of the two other flattening kernels. -/
theorem choose_three_extended {A : Table n K} (hR : R < n) (hn : 2*R ≤ n+d)
    (hd : 3*R ≤ n+2*d+5) (h₁ : (flat A).rank ≤ R) (h₂ : (flat (turn A)).rank ≤ R)
    (h₃ : (flat (turn (turn A))).rank ≤ R) :
    Choice R d A ∨ Choice R d (turn A) ∨ Choice R d (turn (turn A)) := by
  rcases preferred_of_three hR h₁ with h|h|h
  · exact .inl (choose_preferred hn hd h₁ h₂ h₃ h)
  · exact .inr (.inl (choose_preferred hn hd h₂ h₃ h₁ h))
  · exact .inr (.inr (choose_preferred hn hd h₃ h₁ h₂ h))

theorem choose_three {A : Table n K} (hr : 2 ≤ R) (hn : 2*R ≤ n)
    (hd : 3*R ≤ n+2*d+5) (h₁ : (flat A).rank ≤ R) (h₂ : (flat (turn A)).rank ≤ R)
    (h₃ : (flat (turn (turn A))).rank ≤ R) :
    Choice R d A ∨ Choice R d (turn A) ∨ Choice R d (turn (turn A)) :=
  choose_three_extended (by omega) (by omega) hd h₁ h₂ h₃

end TongWorld.ArithmeticCuts.Pencil
