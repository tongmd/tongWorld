import TongWorld.ResidueCP
import TongWorld.RealRecurrence
import TongWorld.RecurrenceLift
import TongWorld.TwistedCycle

/-! # Recurrences as integral lifts of tensors depending on an index sum -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} {n M : ℕ}

/-- A recurrence of length n on a single residue sequence is enough for
a real CP lift with n terms, irrespective of the roots modulo M. -/
theorem recurrence_cp (hn : 0 < n) (hM : 0 < M) (c : Fin n → ℤ)
    (F : ℕ → ℤ) (hF : ∀ k : ℕ, F (k+n) ≡ ∑ i : Fin n, c i * F (k+i.val) [ZMOD (M:ℤ)])
    (p q r : I → ℕ) : ResidueCP M n (fun i j k => F (p i+q j+r k)) := by
  obtain ⟨b,x,hb,hx,hp⟩ := real_recurrence hn hM c
  obtain ⟨u,V,hv,hu⟩ := recurrence_lift hn c b x hb hx hp F hF
  refine ⟨fun l i => u l * x l ^ p i, fun l j => x l ^ q j, fun l k => x l ^ r k,
    fun i j k => V (p i+q j+r k),fun i j k => ?_,fun i j k => hv _⟩
  simpa only [pow_add,mul_assoc] using hu (p i+q j+r k)

/-- Pulling an integral lift back along any label map preserves its
length. An integer scalar can be absorbed in the first real factor. -/
theorem spike_cp [NeZero n] (hM : 2 ≤ M) (d : ℤ) (f : I → ZMod n) :
    ResidueCP M n (fun i j k => if f i + f j = f k then d else 0) := by
  obtain ⟨a,b,c,U,ha,hu⟩ := twisted_cycle (n := n) hM 1
  let e := ZMod.finEquiv n
  refine ⟨fun l i => (d:ℝ)*a (e l) (f i),fun l j => b (e l) (f j),
    fun l k => c (e l) (f k),fun i j k => d * U (f i) (f j) (f k),?_,?_⟩
  · intro i j k
    simp only [mul_assoc (d:ℝ),← Finset.mul_sum,Int.cast_mul]
    apply congrArg ((d:ℝ) * ·)
    exact (e.sum_comp (fun l => a l (f i) * b l (f j) * c l (f k))).trans
      (ha (f i) (f j) (f k))
  · intro i j k
    have eq := (Int.modEq_iff_dvd.mpr (hu (f i) (f j) (f k))).symm.mul_left d
    simpa only [ite_self,mul_ite,mul_one,mul_zero] using eq

end TongWorld.ArithmeticCuts
