import TongWorld.ObserverExtension
import TongWorld.ObserverProjection
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Mean optimal loss on subgrids

Every cyclic shift of a block of distinct offsets selects a subgrid without
replacement. Each such subgrid uses the smaller product law, even though
different shifts of the same array can overlap.
-/

open MeasureTheory
namespace TongWorld.ObserverExtension

variable {Ω Y D : Type*} [MeasurableSpace Ω] {a b r c : ℕ}

private def cyclicOffsets [NeZero r] (har : a ≤ r) (u : Fin a) : Equiv.Perm (Fin r) :=
  Equiv.addLeft (Fin.castLEEmb har u)

private def cyclicInclusion [NeZero r] (har : a ≤ r) (i : Fin r) : Fin a ↪ Fin r :=
  (Fin.castLEEmb har).trans (Equiv.addRight i).toEmbedding

/-- It suffices to couple each individual subgrid to the smaller experiment
by restricting the underlying samples along an injection of coordinate sets. -/
theorem optimum_iid_subgrid_mono {A B : Type*} [Fintype A] [Fintype B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (loss : Y → D → ℝ) [Nonempty D]
    (K : Type*) [Nonempty K] (h0 : ∀ y d, 0 ≤ loss y d)
    (ha : 0 < a) (hb : 0 < b) (har : a ≤ r) (hbc : b ≤ c)
    (small : (A → Ω) → Fin a → Fin b → Y) (big : (B → Ω) → Fin r → Fin c → Y)
    (hsmall : Integrable (fun x => optimum loss (small x) K) (Measure.pi (fun _ : A => μ)))
    (hbig : Integrable (fun x => optimum loss (big x) K) (Measure.pi (fun _ : B => μ)))
    (proj : (Fin a ↪ Fin r) → (Fin b ↪ Fin c) → (A ↪ B))
    (hproj : ∀ e f x u v, small (fun j => x (proj e f j)) u v = big x (e u) (f v)) :
    (∫ x, optimum loss (small x) K ∂Measure.pi (fun _ : A => μ)) ≤
      ∫ x, optimum loss (big x) K ∂Measure.pi (fun _ : B => μ) := by
  letI : NeZero a := ⟨ha.ne'⟩
  letI : NeZero b := ⟨hb.ne'⟩
  letI : NeZero r := ⟨(ha.trans_le har).ne'⟩
  letI : NeZero c := ⟨(hb.trans_le hbc).ne'⟩
  let p (i : Fin r) (j : Fin c) := proj (cyclicInclusion har i) (cyclicInclusion hbc j)
  have hdata (i : Fin r) (j : Fin c) (x : B → Ω) :
      subgrid (big x) (cyclicOffsets har) (cyclicOffsets hbc) i j =
        small (fun k => x (p i j k)) := by
    funext u v
    exact (hproj (cyclicInclusion har i) (cyclicInclusion hbc j) x u v).symm
  refine optimum_expectation_mono loss K h0 (cyclicOffsets har) (cyclicOffsets hbc)
    _ big hbig ?_ _ ?_
  · intro i j
    simp_rw [hdata i j]
    exact ((iid_projection μ (p i j)).integrable_comp hsmall.aestronglyMeasurable).mpr hsmall
  · intro i j
    simp_rw [hdata i j]
    exact iid_projection_integral μ (p i j) hsmall

end TongWorld.ObserverExtension
