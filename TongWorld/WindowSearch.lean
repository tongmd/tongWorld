import TongWorld.WindowAll
import TongWorld.WindowFinite
import TongWorld.WindowLevel

/-! # A terminating finite search for the exponent numerator -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

/-- Test in increasing order and stop at the first cover. -/
def cycleScan (n m R : ℕ) [NeZero m] : ℕ → ℕ → ℕ
  | L, 0 => L
  | L, k+1 => if CoverTest n m L R then L else cycleScan n m R (L+1) k

variable {n m R L : ℕ}

theorem cycle_scan_eq [NeZero m] (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) :
    cycleScan n m R R (n-1-R) = cycleLevel n m R := by
  have hscan (k l : ℕ) (hl : R ≤ l) (ha : l ≤ cycleLevel n m R)
      (hb : cycleLevel n m R ≤ l+k) : cycleScan n m R l k = cycleLevel n m R := by
    induction k generalizing l with
    | zero => rw [cycleScan]; omega
    | succ k ih =>
      rw [cycleScan]
      have he := cycle_level_iff (L:=l) hm hr hR
      rw [window_cover_test (hr.trans hR) hm,and_iff_right hl] at he
      split_ifs with hc
      · exact le_antisymm ha (he.mpr hc)
      have := mt he.mp hc
      exact ih (l+1) (by omega) (by omega) (by omega)
  obtain ⟨ha,_,hb⟩ := cycle_level_spec hm hr hR
  exact hscan _ _ le_rfl ha (by omega)

/-- A numerator is determined uniquely once the exponent denominator
is fixed to be R. -/
theorem cycle_growth_iff [NeZero n] (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) :
    CycleGrowth n m R L R ↔ cycleLevel n m R = L := by
  have h := cycle_rank_growth hm hr hR
  refine ⟨fun h' => ?_,fun he => he ▸ h⟩
  have he := tendsto_nhds_unique h.2 h'.2
  exact_mod_cast (div_left_inj' (by positivity : (R:ℝ) ≠ 0)).mp he

theorem cycle_level_field [NeZero n] (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n)
    (hc : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p^2 ∣ m) :
    cycleLevel n m R = windowLevel n m R :=
  (cycle_growth_iff hm hr hR).mp (window_level_growth hm hr hR hc)

theorem cycle_level_prime [NeZero n] (hn : n.Prime) (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) :
    cycleLevel n m R = primeLevel n m R :=
  (cycle_growth_iff hm hr hR).mp (prime_rank_growth hn hm hr hR)

/-- The exact unit grid is optimal at full rank for every tolerance,
including zero. This part holds for any finite abelian group. -/
theorem multi_full_minimum (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    (hm : 2 ≤ m) (hR : Fintype.card I ≤ R) (ε : ℝ) :
    multiMinimum (fun i j : I => i+j) m R 1 0 ε = 1 := by
  let D := fun i j : I => i+j
  let s := {d | MultiFeasible D m R d ε ∧ d ≡ 0 [MOD 1]}
  obtain ⟨hd,a,b,c,A,G,E,ha,hg,hE⟩ := multi_promote hR (multi_exact_upper I hm)
  have h : 1 ∈ s := by
    refine ⟨⟨hd,a,b,c,A,G,E,ha,hg,hE.trans ?_⟩,by decide⟩
    rw [zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  have hs := Nat.sInf_mem (s:=s) ⟨1,h⟩
  exact le_antisymm (Nat.sInf_le (s:=s) h) hs.1.1

/-- The full cyclic exponent formula, with an executable numerator. -/
theorem cycle_all_ranks [NeZero n] [NeZero m] (hm : 2 ≤ m) (hr : 0 < R) :
    CycleGrowth n m R (if R < n then cycleScan n m R R (n-1-R) else 0) R := by
  split_ifs with hR
  · rw [cycle_scan_eq hm hr hR]
    exact cycle_rank_growth hm hr hR
  have h (ε : ℝ) := multi_full_minimum (ZMod n) hm (R:=R) (by rw [ZMod.card]; omega) ε
  constructor
  · exact ⟨1,1,one_pos,one_pos,fun ε _ _ => by simp [h]⟩
  · simpa only [h,Nat.cast_one,Nat.cast_zero,Real.log_one,zero_div]
      using (tendsto_const_nhds (x:=(0:ℝ)) (f:=𝓝[>] (0:ℝ)))

end TongWorld.ArithmeticCuts
