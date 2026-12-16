import TongWorld.ShiftLimit
import TongWorld.ShiftRecovery
import TongWorld.ShiftRealize

/-! # Realizing the obstruction by one integral tensor

The three kernels of the example occur together on an integral sum
of R products. Exactly one cyclic ordering can be preferred. At
the preferred order both targets fail, while raising the order by three
solves the two target conditions simultaneously.
-/

namespace TongWorld.ArithmeticCuts.Pencil.ShiftLimit
open TriCut Module
variable {n R d k l t : ℕ} {K : Type*} [Field K]

/-- A least leading position in the first kernel, strictly below those
in the other two, for which neither target admits a multiplier. -/
def Stalled (R d : ℕ) (A : Table n K) : Prop :=
  (flat A).rank = R ∧ (flat (turn A)).rank = R ∧ (flat (turn (turn A))).rank = R ∧
  Preferred A ∧ ¬ Preferred (turn A) ∧ ¬ Preferred (turn (turn A)) ∧
  ∀ {t : ℕ} {f g : V n K}, null A ≤ tail n K t → f ∈ null A → AtOrder f t → g ∈ null A →
    t = d+2 ∧ ¬ Reaches (null (turn A)) f g (t-d) ∧
      ¬ Reaches (null (turn (turn A))) f g (t-d)

private theorem earlier {X : Submodule K (V n K)} {x : V n K} {u v : ℕ}
    (hx : x ∈ X) (ho : AtOrder x u) (ht : X ≤ tail n K v) : v ≤ u := by
  obtain ⟨i,rfl,hne⟩ := ho.2
  exact le_of_not_gt fun h => hne (ht hx i h)

private theorem blocks {A : Table n K} (hn : n = t+2*l+6) (hl : 7 ≤ l)
    (h₁ : null A = source n t l K) (h₂ : null (turn A) = target n t l K)
    (h₃ : null (turn (turn A)) = target n t l K)
    (hr₁ : (flat A).rank = R) (hr₂ : (flat (turn A)).rank = R)
    (hr₃ : (flat (turn (turn A))).rank = R) (ht : t = d+2) : Stalled R d A := by
  have hx : mono n K t ∈ source n t l K := source_mono
  have ho := mono_order K (by omega : t < n)
  have hpre : PreferMissing (source n t l K) (target n t l K) t := prefer hl
  refine ⟨hr₁,hr₂,hr₃,?_,?_,?_,?_⟩
  · unfold Preferred
    rw [h₁,h₂,h₃]
    exact ⟨t,_,hx,ho,source_tail,target_tail,target_tail,hpre,hpre⟩
  · rintro ⟨u,f,hf,hu,_,_,h,_,_⟩
    change null A ≤ _ at h
    rw [h₁] at h
    rw [h₂] at hf
    have := earlier hx ho h
    have := earlier hf hu (target_strict hl)
    omega
  · rintro ⟨u,f,hf,hu,_,h,_,_,_⟩
    change null A ≤ _ at h
    rw [h₁] at h
    rw [h₃] at hf
    have := earlier hx ho h
    have := earlier hf hu (target_strict hl)
    omega
  intro u f g hu hf hfo hg
  rw [h₁] at hu hf hg
  have h₀ := earlier hx ho hu
  have h₁' := earlier hf hfo source_tail
  have he : u = t := by omega
  subst u
  rw [h₂,h₃,show t-d = 2 by omega]
  have h := not_reaches hn hl hf hg hfo
  exact ⟨ht,h,h⟩

/-- Here k is the kernel dimension and R = k+d. The desired rank
numerator is n−d = 2k. The choice can be made above the least order. -/
theorem stalled_tensor (K : Type*) [Field K] (hn : n = 2*k+d) (hk : 11 ≤ k) :
    ∃ T : Table n ℤ, CP (k+d) T ∧
      Stalled (k+d) d (fun i j l => (T i j l : K)) ∧
      Choice (k+d) d (fun i j l => (T i j l : K)) := by
  have he : n = d+2+2*(k-4)+6 := by omega
  have hl : 7 ≤ k-4 := by omega
  have hx : finrank K (source n (d+2) (k-4) K) = n-(k+d) :=
    (source_rank K he).trans (by omega)
  have hy : finrank K (target n (d+2) (k-4) K) = n-(k+d) :=
    (target_rank K he hl).trans (by omega)
  obtain ⟨A,h₁,h₂,h₃,r₁,r₂,r₃,T,hT,hA⟩ :=
    realize_coords_cp (by omega : k+d ≤ n) hx hy hy
  refine ⟨T,hT,?_⟩
  rw [← hA]
  refine ⟨blocks he hl h₁ h₂ h₃ r₁ r₂ r₃ rfl,?_⟩
  obtain ⟨f,g,hf,hg,ho,ht,hr⟩ := recovery_tail K he hl
  unfold Choice
  rw [h₁,h₂,h₃]
  refine ⟨d+2+3,f,g,g,by omega,hf,hg,hg,ho,ht,ht,?_⟩
  rw [show d+2+3-d=5 by omega]
  exact ⟨hr,hr⟩

end TongWorld.ArithmeticCuts.Pencil.ShiftLimit
