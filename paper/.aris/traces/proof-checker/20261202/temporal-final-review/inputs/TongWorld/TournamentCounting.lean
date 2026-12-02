import TongWorld.TournamentOrder
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin

/-! # Actual finite worlds and the number of ordered worlds

The world type contains all Boolean encodings of pair orientations satisfying
the tournament laws. Ordered worlds form a subtype selected by absence of a
directed triangle. Their equivalence with permutations is constructed from
incoming-neighbor ranks, not assumed as a cardinality axiom.
-/

namespace TongWorld.TemporalSelection

def TournamentWorld (n : ℕ) :=
  {B : Fin n → Fin n → Bool // IsTournament (fun u v => B u v = true)}

noncomputable instance (n : ℕ) : Fintype (TournamentWorld n) := by
  classical
  unfold TournamentWorld
  infer_instance

abbrev tournamentEdge {n : ℕ} (w : TournamentWorld n) (u v : Fin n) : Prop :=
  w.val u v = true

def OrderedWorld (n : ℕ) :=
  {w : TournamentWorld n // ¬ HasDirectedTriangle (tournamentEdge w)}

noncomputable instance (n : ℕ) : Fintype (OrderedWorld n) := by
  classical
  unfold OrderedWorld
  infer_instance

/-- Every permutation constructs an actual Boolean world encoding. -/
def orderedWorldOfPerm {n : ℕ} (ρ : Equiv.Perm (Fin n)) : OrderedWorld n := by
  refine ⟨⟨fun u v => decide (ρ u < ρ v), ?_⟩, ?_⟩
  · simpa only [decide_eq_true_eq] using
      isTournament_of_injective_coordinate ρ ρ.injective
  · change ¬ HasDirectedTriangle (fun u v => decide (ρ u < ρ v) = true)
    simpa only [decide_eq_true_eq] using coordinate_triangle_free ρ

@[simp] theorem orderedWorldOfPerm_edge {n : ℕ} (ρ : Equiv.Perm (Fin n))
    (u v : Fin n) : tournamentEdge (orderedWorldOfPerm ρ).val u v ↔ ρ u < ρ v := by
  change decide (ρ u < ρ v) = true ↔ ρ u < ρ v
  simp

/-- The rank constructed from a permutation's pairwise directions recovers
the permutation value by counting its complete lower interval. -/
theorem tournamentRank_of_perm {n : ℕ} (ρ : Equiv.Perm (Fin n)) (v : Fin n) :
    tournamentRank (tournamentEdge (orderedWorldOfPerm ρ).val) v = (ρ v).val := by
  classical
  unfold tournamentRank
  calc
    (tournamentPredecessors (tournamentEdge (orderedWorldOfPerm ρ).val) v).card =
        (Finset.Iio (ρ v)).card := by
      apply Finset.card_bij (fun u _ => ρ u)
      · intro u hu
        exact Finset.mem_Iio.mpr ((orderedWorldOfPerm_edge ρ u v).1
          ((mem_tournamentPredecessors _ u v).1 hu))
      · intro u hu w hw he
        exact ρ.injective he
      · intro w hw
        refine ⟨ρ.symm w, ?_, ρ.apply_symm_apply w⟩
        apply (mem_tournamentPredecessors _ _ v).2
        apply (orderedWorldOfPerm_edge ρ _ v).2
        simpa using Finset.mem_Iio.mp hw
    _ = (ρ v).val := Fin.card_Iio _

/-- A world in the ordered class yields a literal permutation of its labels. -/
noncomputable def orderedRankPerm {n : ℕ} (w : OrderedWorld n) :
    Equiv.Perm (Fin n) :=
  (tournamentRankEquiv (tournamentEdge w.val) w.val.property w.property).trans
    (finCongr (Fintype.card_fin n))

theorem orderedRankPerm_val {n : ℕ} (w : OrderedWorld n) (v : Fin n) :
    (orderedRankPerm w v).val = tournamentRank (tournamentEdge w.val) v := rfl

theorem orderedRankPerm_edge {n : ℕ} (w : OrderedWorld n) (u v : Fin n) :
    tournamentEdge w.val u v ↔ orderedRankPerm w u < orderedRankPerm w v := by
  exact tournament_edge_iff_rank_lt (tournamentEdge w.val)
    w.val.property w.property u v

theorem orderedRankPerm_ofPerm {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    orderedRankPerm (orderedWorldOfPerm ρ) = ρ := by
  apply Equiv.ext
  intro v
  apply Fin.ext
  exact tournamentRank_of_perm ρ v

theorem orderedWorldOfPerm_rank {n : ℕ} (w : OrderedWorld n) :
    orderedWorldOfPerm (orderedRankPerm w) = w := by
  apply Subtype.ext
  apply Subtype.ext
  funext u v
  apply Bool.eq_iff_iff.mpr
  exact (orderedWorldOfPerm_edge (orderedRankPerm w) u v).trans
    (orderedRankPerm_edge w u v).symm

/-- The equivalence proves the exact count of the favorable class. -/
noncomputable def orderedWorldPermEquiv (n : ℕ) :
    OrderedWorld n ≃ Equiv.Perm (Fin n) where
  toFun := orderedRankPerm
  invFun := orderedWorldOfPerm
  left_inv := orderedWorldOfPerm_rank
  right_inv := orderedRankPerm_ofPerm

theorem card_orderedWorld (n : ℕ) : Fintype.card (OrderedWorld n) = n.factorial := by
  rw [Fintype.card_congr (orderedWorldPermEquiv n), Fintype.card_perm,
    Fintype.card_fin]

instance (n : ℕ) : Nonempty (OrderedWorld n) :=
  ⟨orderedWorldOfPerm (Equiv.refl _)⟩

instance (n : ℕ) : Nonempty (TournamentWorld n) :=
  ⟨(orderedWorldOfPerm (Equiv.refl (Fin n))).val⟩

/-- A coarse count bound from the actual Boolean encoding, requiring no
closed-form theorem about tournaments. -/
theorem card_tournamentWorld_le (n : ℕ) :
    Fintype.card (TournamentWorld n) ≤ 2 ^ (n * n) := by
  have hc := Fintype.card_le_of_injective
    (fun w : TournamentWorld n => w.val) Subtype.val_injective
  simpa [Fintype.card_fun, ← pow_mul] using hc

end TongWorld.TemporalSelection
