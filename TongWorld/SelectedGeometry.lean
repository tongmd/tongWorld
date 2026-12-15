import TongWorld.SelectedKernels
import TongWorld.ShortRelations

/-!
# Posterior local geometry from the actual button test

A single event controls all centres of a sampled world. Its probability
combines the posterior probability of noncommutation with a uniform
short-relation bound on kernels. The radius can grow with the state count.
-/

namespace TongWorld.RecordQuotient
open LocalLatticeClock Filter
open scoped Classical Topology
noncomputable section

variable {d : ℕ} {X : Type*}

/-- No nonzero relation can have length at most four times the radius. -/
def chartKernel (r : ℕ) (L : IndexKernel d X) : Prop :=
  NoShort (projection L.val) r

variable [Fintype X]

theorem selected_local_geometry (o : X) (hd : 0 < d) (r M : ℕ) :
    0 ≤ 1 - selectedKernelMass o (chartKernel (d := d) r) M ∧
    1 - selectedKernelMass o (chartKernel (d := d) r) M ≤
      reachableDeficit d o M + (12 * (r:ℝ))^d / Nat.card X := by
  letI : Finite (IndexKernel d X) := kernels_finite o
  letI := Fintype.ofFinite (IndexKernel d X)
  let Bad := HasShort (d := d) (X := X) (4*r)
  have hcomp : Nat.card {L : IndexKernel d X // chartKernel r L} +
      Nat.card {L : IndexKernel d X // Bad L} = Nat.card (IndexKernel d X) := by
    have hc : chartKernel (d := d) (X := X) r = fun L => ¬Bad L :=
      funext fun L => propext (noShort_iff r L)
    rw [hc, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      add_comm, Fintype.card_subtype_compl]
    have hle := Fintype.card_subtype_le Bad
    omega
  have hp : 0 < (Nat.card (IndexKernel d X):ℝ) := by exact_mod_cast indexKernel_pos o hd
  let b := (Nat.card {L // Bad L}:ℝ) / Nat.card (IndexKernel d X)
  have hsum : (Nat.card {L : IndexKernel d X // chartKernel r L} : ℝ) /
      Nat.card (IndexKernel d X) = 1 - b := by
    apply eq_sub_of_add_eq
    unfold b
    rw [← add_div, ← Nat.cast_add, hcomp,div_self hp.ne']
  have hb : 0 ≤ b := by unfold b; positivity
  have hupper : b ≤ (12 * (r:ℝ))^d / Nat.card X := by
    have h := short_relation_bound o hd (4*r)
    push_cast at h
    rw [show (3:ℝ)*(4*r) = 12*r by ring] at h
    exact h
  obtain ⟨hlo,hhi⟩ := reachableDeficit_bounds o M hd
  rw [selectedKernel_identity o _ M hd, hsum]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hhi) hb]
  · nlinarith [mul_nonneg hlo hb]

/-- A fully numerical bound when the prescribed number of rounds is used. -/
theorem selected_geometry_finite (o : X) (hd : 0 < d) (hn : 2 ≤ Nat.card X) (r : ℕ) :
    1 - selectedKernelMass o (chartKernel (d := d) r) (selectionRounds d (Nat.card X)) ≤
      (1 + (12 * (r:ℝ))^d) / Nat.card X := by
  rw [add_div]
  exact (selected_local_geometry o hd r _).2.trans
    (add_le_add (reachable_selection_bound o hd hn) le_rfl)

omit [Fintype X] in
/-- The actual tuple admits a pointed relabelling by the selected quotient.
The isometry and the button rule hold at every centre at once. -/
theorem selected_geometry_chart (o : X) {r : ℕ} (hr : 0 < r)
    {w : ReachableWorlds d o} (hw : selectedKernelEvent (chartKernel r) w) :
    ∃ K : Kernel d, Realizes K o w.val ∧ NoShort (projection K) r ∧
      ∀ x : Lattice d ⧸ K,
        ∃ e : GridBall d r ≃
          {y // wordDist (projection K) (projection_surjective K) x y ≤ r},
          (∀ u v, wordDist (projection K) (projection_surjective K)
            (e u).val (e v).val = length₁ (v.val-u.val)) ∧
          (∀ u v a, (e u).val + projection K (step a) = (e v).val ↔ u.val + step a = v.val) ∧
          IsClock (projection K) x r (wordDist (projection K) (projection_surjective K) x) := by
  obtain ⟨u,he,hu⟩ := hw
  let K := (kernelOf o u).val
  have h : NoShort (projection K) r := hu
  refine ⟨K,he ▸ kernelOf_spec o u,h,fun x => ?_⟩
  exact ⟨localChart _ (projection_surjective K) h x,
    fun p q => ambient_distance _ _ h x _ _ p.property q.property,
    fun p q a => internal_label _ hr h x _ _ p.property q.property a,
    (local_clock _ (projection_surjective K) h hr x).1⟩

/-- Along any growing state sequence, the full posterior concentrates on
the common chart event as soon as the radius satisfies r^d / n → 0. -/
theorem selected_geometry_limit (hd : 0 < d)
    (Y : ℕ → Type*) [∀ n, Fintype (Y n)] (o : ∀ n, Y n)
    (hg : Tendsto (fun n => Nat.card (Y n)) atTop atTop)
    (r : ℕ → ℕ)
    (hr : Tendsto (fun n => (r n:ℝ)^d / Nat.card (Y n)) atTop (𝓝 0)) :
    Tendsto (fun n => selectedKernelMass (o n) (chartKernel (d := d) (r n))
      (selectionRounds d (Nat.card (Y n)))) atTop (𝓝 1) := by
  have hu := (reachable_selection_limit hd Y o hg).add (hr.const_mul ((12:ℝ)^d))
  simp only [mul_zero,add_zero] at hu
  have hs (n : ℕ) := selected_local_geometry (o n) hd (r n) (selectionRounds d (Nat.card (Y n)))
  have h := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => (hs n).1) (fun n => by
      simpa only [mul_pow,mul_div_assoc] using (hs n).2)
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h

end
end TongWorld.RecordQuotient
