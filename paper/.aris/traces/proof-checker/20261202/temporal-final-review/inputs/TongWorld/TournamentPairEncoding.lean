import TongWorld.TournamentCounting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic

/-! # Exact size of the unoriented world ensemble

One independent bit encodes each unordered pair. The numerical label order is
used only to enumerate pairs; both directions remain independently available.
This constructs an equivalence, hence counts every tournament exactly once.
-/

namespace TongWorld.TemporalSelection
open scoped BigOperators

abbrev TournamentPair (n : ℕ) := Σ v : Fin n, Fin v.val

def tournamentPairLow {n : ℕ} (p : TournamentPair n) : Fin n :=
  ⟨p.2.val, lt_trans p.2.isLt p.1.isLt⟩

def tournamentBits {n : ℕ} (w : TournamentWorld n) : TournamentPair n → Bool :=
  fun p => w.val (tournamentPairLow p) p.1

def bitOrientation {n : ℕ} (bits : TournamentPair n → Bool) (u v : Fin n) : Bool :=
  if h : u < v then bits ⟨v, ⟨u.val, h⟩⟩
  else if h' : v < u then !(bits ⟨u, ⟨v.val, h'⟩⟩) else false

theorem bitOrientation_diag {n : ℕ} (bits : TournamentPair n → Bool) (v : Fin n) :
    bitOrientation bits v v = false := by
  simp [bitOrientation]

theorem bitOrientation_reverse {n : ℕ} (bits : TournamentPair n → Bool)
    {u v : Fin n} (hne : u ≠ v) :
    bitOrientation bits v u = !(bitOrientation bits u v) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [bitOrientation, hlt, not_lt_of_ge hlt.le]
  · simp [bitOrientation, hgt, not_lt_of_ge hgt.le]

theorem bitOrientation_isTournament {n : ℕ} (bits : TournamentPair n → Bool) :
    IsTournament (fun u v => bitOrientation bits u v = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp [bitOrientation_diag]
  · intro u v huv hvu
    have hne : u ≠ v := by
      intro he
      subst v
      simp [bitOrientation_diag] at huv
    rw [bitOrientation_reverse bits hne, huv] at hvu
    contradiction
  · intro u v hne
    cases hb : bitOrientation bits u v with
    | false =>
        right
        change bitOrientation bits v u = true
        rw [bitOrientation_reverse bits hne, hb]
        rfl
    | true => exact Or.inl hb

def tournamentOfBits {n : ℕ} (bits : TournamentPair n → Bool) : TournamentWorld n :=
  ⟨bitOrientation bits, bitOrientation_isTournament bits⟩

theorem tournamentWorld_diag {n : ℕ} (w : TournamentWorld n) (v : Fin n) :
    w.val v v = false := by
  have hd := w.property.1 v
  cases hv : w.val v v <;> simp_all

theorem tournamentWorld_reverse {n : ℕ} (w : TournamentWorld n)
    {u v : Fin n} (hne : u ≠ v) : w.val v u = !(w.val u v) := by
  cases huv : w.val u v <;> cases hvu : w.val v u
  · rcases w.property.2.2 u v hne with h | h <;> simp_all
  · rfl
  · rfl
  · exact False.elim (w.property.2.1 u v huv hvu)

theorem tournamentBits_ofBits {n : ℕ} (bits : TournamentPair n → Bool) :
    tournamentBits (tournamentOfBits bits) = bits := by
  funext p
  rcases p with ⟨v, u⟩
  change bitOrientation bits ⟨u.val, lt_trans u.isLt v.isLt⟩ v = bits ⟨v, u⟩
  simp only [bitOrientation, show (⟨u.val, lt_trans u.isLt v.isLt⟩ : Fin n) < v
    from u.isLt, dif_pos]

theorem tournamentOfBits_bits {n : ℕ} (w : TournamentWorld n) :
    tournamentOfBits (tournamentBits w) = w := by
  apply Subtype.ext
  funext u v
  change bitOrientation (tournamentBits w) u v = w.val u v
  by_cases huv : u < v
  · simp [bitOrientation, huv, tournamentBits, tournamentPairLow]
  · by_cases hvu : v < u
    · have hne : u ≠ v := fun he => by subst v; exact lt_irrefl _ hvu
      simp [bitOrientation, huv, hvu, tournamentBits, tournamentPairLow,
        tournamentWorld_reverse w hne]
    · have he : u = v := le_antisymm (le_of_not_gt hvu) (le_of_not_gt huv)
      subst v
      simp [bitOrientation_diag, tournamentWorld_diag]

def tournamentBitsEquiv (n : ℕ) : TournamentWorld n ≃ (TournamentPair n → Bool) where
  toFun := tournamentBits
  invFun := tournamentOfBits
  left_inv := tournamentOfBits_bits
  right_inv := tournamentBits_ofBits

theorem card_tournamentPair (n : ℕ) : Fintype.card (TournamentPair n) = n.choose 2 := by
  simp only [TournamentPair, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id,
    Nat.choose_two_right]

/-- The full world count follows from an actual equivalence with independent
pair bits. No acyclicity or temporal order restriction enters this count. -/
theorem card_tournamentWorld (n : ℕ) :
    Fintype.card (TournamentWorld n) = 2 ^ (n.choose 2) := by
  rw [Fintype.card_congr (tournamentBitsEquiv n), Fintype.card_fun,
    Fintype.card_bool, card_tournamentPair]

end TongWorld.TemporalSelection
