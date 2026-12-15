import TongWorld.WindowGrowth

/-! # The least degree of a modular cover -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- The degree of the first polynomial must also pay for grid spacing. -/
noncomputable def cycleLevel (n m R : ℕ) : ℕ :=
  sInf {L | R ≤ L ∧ WindowCover n m L R}

variable {n m R L : ℕ}

theorem cycle_level_le (hr : R ≤ L) (h : WindowCover n m L R) :
    cycleLevel n m R ≤ L :=
  Nat.sInf_le (s:={l | R ≤ l ∧ WindowCover n m l R}) ⟨hr,h⟩

theorem cycle_level_spec (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) :
    R ≤ cycleLevel n m R ∧ WindowCover n m (cycleLevel n m R) R ∧
      cycleLevel n m R ≤ n-1 := by
  letI : Fact (1 < m) := ⟨hm⟩
  let P := ∑ i ∈ Finset.range n, (X : Polynomial (ZMod m))^i
  have hp : P.Monic := monic_geom_sum_X (by omega)
  have hl : (X-1 : Polynomial (ZMod m)).Monic := by simpa using monic_X_sub_C (1:ZMod m)
  have dl : (X-1 : Polynomial (ZMod m)).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1:ZMod m)
  have h : P*(X-1) = X^n-1 := geom_sum_mul X n
  have hd := hp.natDegree_mul hl
  have dn : (X^n-1 : Polynomial (ZMod m)).natDegree = n := by
    simpa using (natDegree_X_pow_sub_C (n:=n) (r:=(1:ZMod m)))
  rw [h,dn,dl] at hd
  have hc : WindowCover n m (n-1) R :=
    window_pad hm P _ hp (by omega) hl (by omega) h
  have he : R ≤ cycleLevel n m R ∧ WindowCover n m (cycleLevel n m R) R :=
    Nat.sInf_mem (s:={l | R ≤ l ∧ WindowCover n m l R}) ⟨n-1,by omega,hc⟩
  exact ⟨he.1,he.2,cycle_level_le (by omega) hc⟩

theorem cycle_level_iff (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) :
    cycleLevel n m R ≤ L ↔ R ≤ L ∧ WindowCover n m L R := by
  refine ⟨fun h => ?_,fun h => cycle_level_le h.1 h.2⟩
  obtain ⟨hl,⟨P,Q,hp,hpl,hq,hqr,he⟩,_⟩ := cycle_level_spec hm hr hR
  exact ⟨hl.trans h,window_pad_dvd hm P Q hp (hpl.le.trans h) hq hqr.le he⟩

/-- A failing global bound with L ≥ R fails at one prime power. -/
theorem cycle_level_witness (hm : 2 ≤ m) (hl : R < cycleLevel n m R) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p^k ∣ m ∧
      ¬ WindowCover n (p^k) (cycleLevel n m R-1) R := by
  by_contra! h
  have hc := window_glue (n:=n) (L:=cycleLevel n m R-1) (R:=R) hm h
  have := cycle_level_le (by omega) hc
  omega

end TongWorld.ArithmeticCuts
