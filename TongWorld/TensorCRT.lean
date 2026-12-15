import TongWorld.TensorBudget
import TongWorld.CutCRT

/-! # A common low CP rank output by lifting the mode factors

Each modulus may select a different list of support points.
Only the allowed number of terms is shared between the local lists.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical
variable {I J V : Type*} {A : V → Type*}

def onSupport (e : I ↪ Entries A) (f : I → ℕ) (x : Entries A) : ℕ :=
  if h : x ∈ Set.range e then f h.choose else 0

theorem onSupport_at (e : I ↪ Entries A) (f : I → ℕ) (i : I) :
    onSupport e f (e i) = f i := by
  have h : e i ∈ Set.range e := ⟨i,rfl⟩
  unfold onSupport
  rw [dif_pos h,e.injective h.choose_spec]

variable [Fintype V]

private theorem delta_product (x y : Entries A) :
    (∏ v, if x v = y v then (1:ℕ) else 0) = if x = y then 1 else 0 := by
  by_cases he : x = y
  · simp [he]
  rw [if_neg he]
  obtain ⟨v,hv⟩ := Function.ne_iff.mp he
  exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

private theorem modEq_prod {b : ℕ} (f g : V → ℕ) (h : ∀ v, f v ≡ g v [MOD b]) :
    (∏ v, f v) ≡ (∏ v, g v) [MOD b] := by
  suffices ∀ S : Finset V, (∏ v ∈ S, f v) ≡ (∏ v ∈ S, g v) [MOD b] from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Nat.ModEq.refl _
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha]; exact (h a).mul ih

/-- One set of real factors for the numerator, with no dependence on a cut. -/
theorem tensor_crt [Fintype J] {R : ℕ}
    (e : I ↪ Entries A) (b : J → ℕ) (hb : ∀ j, 0 < b j)
    (hp : Pairwise (fun i j => Nat.Coprime (b i) (b j))) (c : I → ℕ)
    (hs : ∀ j, ∃ k : Fin R ↪ I, ∀ i, i ∉ Set.range k → b j ∣ c i) :
    ∃ B : Entries A → ℤ, CPBound R (fun x => (B x:ℝ)) ∧
      ∀ x, ((∏ j, b j : ℕ) : ℤ) ∣ B x - (onSupport e c x:ℤ) := by
  choose k hk using hs
  let lift (z : J → ℕ) := Nat.chineseRemainderOfFinset z b Finset.univ
    (fun i _ => (hb i).ne') (hp.set_pairwise _)
  let a (r : Fin R) (j : J) := c (k j r)
  let u (r : Fin R) (v : V) (y : A v) (j : J) := if y = e (k j r) v then (1:ℕ) else 0
  let g (r : Fin R) := (lift (a r)).val
  let f (r : Fin R) (v : V) (y : A v) := (lift (u r v y)).val
  let B (x : Entries A) : ℤ := ∑ r, (g r:ℤ) * ∏ v, (f r v (x v):ℤ)
  refine ⟨B,⟨fun r => (g r:ℝ),fun r v y => (f r v y:ℝ),fun x => ?_⟩,?_⟩
  · simp [B]
  intro x
  rw [Nat.cast_prod]
  have hcp : Pairwise (fun i j => IsCoprime (b i : ℤ) (b j : ℤ)) :=
    fun {_ _} h => (hp h).isCoprime
  refine Fintype.prod_dvd_of_coprime hcp (fun j => ?_)
  have hmul (r : Fin R) :
      (b j:ℤ) ∣ ((g r:ℤ) * ∏ v, (f r v (x v):ℤ)) -
        (if x = e (k j r) then (c (k j r):ℤ) else 0) := by
    have h := ((lift (a r)).property j (Finset.mem_univ _)).mul
      (modEq_prod (fun v => f r v (x v)) (fun v => u r v (x v) j)
        (fun v => (lift (u r v (x v))).property j (Finset.mem_univ _)))
    have h' := h.symm.dvd
    dsimp only [u] at h'
    rw [delta_product] at h'
    simpa only [g,a,Nat.cast_mul,Nat.cast_prod,mul_ite,mul_one,mul_zero,
      apply_ite Nat.cast,Nat.cast_zero] using h'
  have hsum := Finset.dvd_sum (s := Finset.univ) (fun r _ => hmul r)
  rw [Finset.sum_sub_distrib] at hsum
  have hrest : (b j:ℤ) ∣ (∑ r, if x = e (k j r) then (c (k j r):ℤ) else 0) -
      (onSupport e c x:ℤ) := by
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hx
      rw [onSupport_at]
      by_cases hi : i ∈ Set.range (k j)
      · obtain ⟨r,rfl⟩ := hi
        simp [Function.Embedding.apply_eq_iff_eq]
      · have hn (r : Fin R) : e i ≠ e (k j r) := fun h => hi ⟨r,(e.injective h).symm⟩
        simpa only [if_neg (hn _),Finset.sum_const_zero,zero_sub,dvd_neg] using
          (show (b j:ℤ) ∣ (0:ℤ) - (c i:ℤ) by simpa using (Int.natCast_dvd_natCast.mpr (hk j i hi)))
    · have hn (r : Fin R) : x ≠ e (k j r) := fun h => hx ⟨_,h.symm⟩
      simp [hn,onSupport,hx]
  simpa only [B,sub_add_sub_cancel] using dvd_add hsum hrest

end TongWorld.ArithmeticCuts
end
