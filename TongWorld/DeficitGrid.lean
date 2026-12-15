import TongWorld.DeficitProduct
import TongWorld.MultiTransport

/-! # A uniform grid progression for complementary ranks -/

namespace TongWorld.ArithmeticCuts

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {m s n : ℕ} {ε : ℝ}

/-- With s low labels, keeping N−s terms leaves exactly one low
addition table divided by the grid size. -/
theorem deficit_grid (hs : 0 < s) (hn : 2 ≤ n) (hN : Fintype.card I = s*n)
    (hm : 2 ≤ m) (q : ℕ)
    (he : (n:ℝ) ≤ ((↑(n*(1+m*n*q):ℕ):ℝ)*ε)^2) :
    MultiFeasible (fun i j : I => i+j) m (Fintype.card I - s) (n*(1+m*n*q)) ε := by
  obtain ⟨k,a,b,ha,hb,e,hcard,hadd⟩ := mixed_coordinates I hs ⟨n,hN⟩
  letI := ha
  letI := hb
  have hY : Fintype.card (∀ j, ZMod (b j)) = n := by
    have hx := Fintype.card_congr e
    rw [Fintype.card_prod,hcard,hN] at hx
    exact Nat.eq_of_mul_eq_mul_left hs hx
  have hp : ∏ j, b j = n := by simpa only [Fintype.card_pi,ZMod.card] using hY
  have hx : ∏ j, a j = s := by simpa only [Fintype.card_pi,ZMod.card] using hcard
  let d := n*(1+m*n*q)
  have hd : 0 < d := by
    unfold d
    have : 0 < n := by omega
    positivity
  have hD := deficit_weights b (fun j => NeZero.pos _) hm (hn.trans_eq hp.symm) q
  dsimp only at hD
  rw [hp] at hD
  obtain ⟨D,hprod,hd1,hv⟩ := hD
  have hh := deficit_product a b (hm.trans (Nat.le_mul_of_pos_right _ hd)) D hd1 hv
  dsimp only at hh
  rw [Finset.prod_mul_distrib,hx,hp,hprod,← hN] at hh
  let p (x y : ∀ j, ZMod (a j)) : ∀ j, ZMod (b j) :=
    fun j => if a j ≤ (x j).val+(y j).val then 1 else 0
  have h' := deficit_transfer p hd (show (Fintype.card (∀ j, ZMod (b j)):ℝ) ≤
    ((d:ℝ)*ε)^2 by rw [hY]; exact he) hh
  exact multi_reindex e (fun x y => hadd x.1 y.1 x.2 y.2) h'

end TongWorld.ArithmeticCuts
