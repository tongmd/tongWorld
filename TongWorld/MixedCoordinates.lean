import TongWorld.CyclicCoordinates
import Mathlib.Algebra.GCDMonoid.Nat

/-! # Mixed radix coordinates on a finite abelian group -/

namespace TongWorld.ArithmeticCuts

/-- Distribute a divisor of a finite product among the factors. -/
private theorem mixed_divisor {J : Type*} [DecidableEq J] (n : J → ℕ) (s : Finset J)
    {R : ℕ} (hd : R ∣ ∏ j ∈ s, n j) :
    ∃ a : J → ℕ, (∏ j ∈ s, a j) = R ∧ ∀ j, a j ∣ n j := by
  induction s using Finset.induction_on generalizing R with
  | empty =>
    rw [Finset.prod_empty,Nat.dvd_one] at hd
    exact ⟨fun _ => 1,by rw [Finset.prod_empty,hd],fun _ => one_dvd _⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hd
    obtain ⟨p,q,hp,hq,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨a,ha,hn⟩ := ih hq
    refine ⟨fun j => if j = i then p else a j,?_,fun j => ?_⟩
    · rw [Finset.prod_insert hi,if_pos rfl,← ha]
      exact congrArg (p * ·) (Finset.prod_congr rfl fun j hj =>
        if_neg (show j ≠ i from fun h => hi (h ▸ hj)))
    · dsimp only
      split
      next h => exact h.symm ▸ hp
      next => exact hn _

def mixedDigit {a b : ℕ} (x : ZMod a) (u : ZMod b) : ZMod (a*b) :=
  x.val + (a : ZMod (a*b))*u.val

/-- Reduction modulo b in the high digit is invisible modulo ab. -/
private theorem mixed_high (a b t : ℕ) :
    (a : ZMod (a*b)) * (↑(t % b) : ZMod (a*b)) = (a : ZMod (a*b))*t := by
  have h := congrArg (fun n : ℕ => (a : ZMod (a*b))*n) (Nat.mod_add_div t b)
  have hz : (a : ZMod (a*b))*b = 0 := by rw [← Nat.cast_mul,ZMod.natCast_self]
  simpa only [Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc,hz,zero_mul,add_zero] using h

theorem mixed_carry {a b : ℕ} [NeZero a] [NeZero b]
    (x y : ZMod a) (u v : ZMod b) :
    mixedDigit x u + mixedDigit y v =
      mixedDigit (x+y) (u+v+(if a ≤ x.val+y.val then 1 else 0)) := by
  let c : ℕ := if a ≤ x.val+y.val then 1 else 0
  have hx : x.val+y.val = (x+y).val + a*c := by
    by_cases h : a ≤ x.val+y.val
    · simpa only [c,if_pos h,mul_one] using ZMod.val_add_val_of_le h
    · simp only [c,if_neg h,mul_zero,add_zero,ZMod.val_add_of_lt (not_le.mp h)]
  have hu : (u+v+(if a ≤ x.val+y.val then 1 else 0)).val = (u.val+v.val+c)%b := by
    rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    simp [c]
  unfold mixedDigit
  rw [hu,mixed_high,add_add_add_comm,← Nat.cast_add,hx,Nat.cast_add,Nat.cast_mul,
    Nat.cast_add,Nat.cast_add,mul_add,mul_add]
  ac_rfl

private theorem mixed_surjective {a b : ℕ} [NeZero a] [NeZero b] (z : ZMod (a*b)) :
    ∃ x : ZMod a, ∃ u : ZMod b, mixedDigit x u = z := by
  have hb : z.val / a < b := (Nat.div_lt_iff_lt_mul (NeZero.pos a)).mpr
    (z.val_lt.trans_eq (Nat.mul_comm _ _))
  refine ⟨z.val,↑(z.val/a),?_⟩
  unfold mixedDigit
  rw [ZMod.val_natCast,ZMod.val_natCast_of_lt hb,← Nat.cast_mul,← Nat.cast_add,
    Nat.mod_add_div,ZMod.natCast_zmod_val]

theorem mixed_digit_injective {a b : ℕ} [NeZero a] [NeZero b] :
    Function.Injective (fun p : ZMod a × ZMod b => mixedDigit p.1 p.2) := by
  apply Function.Bijective.injective
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro z
    obtain ⟨x,u,hu⟩ := mixed_surjective z
    exact ⟨(x,u),hu⟩
  · rw [Fintype.card_prod,ZMod.card,ZMod.card,ZMod.card]

theorem mixed_digit_reduce {a b : ℕ} [NeZero a] [NeZero b] (x : ZMod a) (u : ZMod b) :
    ZMod.castHom (dvd_mul_right a b) (ZMod a) (mixedDigit x u) = x := by
  simp only [mixedDigit,map_add,map_mul,map_natCast,ZMod.natCast_zmod_val,
    ZMod.natCast_self,zero_mul,add_zero]

/-- An arbitrary divisor R determines a quotient of size R. Low digits
label the quotient, and each wrap contributes one to its high digit. -/
theorem mixed_coordinates (I : Type*) [Fintype I] [AddCommGroup I] {R : ℕ}
    (hR : 0 < R) (hd : R ∣ Fintype.card I) :
    ∃ (k : ℕ) (a b : Fin k → ℕ) (ha : ∀ j, NeZero (a j)) (hb : ∀ j, NeZero (b j)),
      letI := ha
      letI := hb
      ∃ e : ((∀ j, ZMod (a j)) × (∀ j, ZMod (b j))) ≃ I,
        Fintype.card (∀ j, ZMod (a j)) = R ∧
        ∀ x y u v, e (x,u) + e (y,v) =
          e (x+y,u+v+(fun j => if a j ≤ (x j).val+(y j).val then 1 else 0)) := by
  obtain ⟨k,n,hn,⟨σ⟩⟩ := cyclic_equiv I
  have hr : R ∣ ∏ j, n j := by
    letI (j : Fin k) : NeZero (n j) := ⟨(hn j).ne'⟩
    simpa only [Fintype.card_congr σ.toEquiv,Fintype.card_pi,ZMod.card] using hd
  obtain ⟨a,hprod,hdiv⟩ := mixed_divisor n Finset.univ hr
  choose b h using hdiv
  have ha (j : Fin k) : NeZero (a j) :=
    ⟨(Nat.pos_of_dvd_of_pos ((Finset.dvd_prod_of_mem a (Finset.mem_univ j)).trans
      (dvd_of_eq hprod)) hR).ne'⟩
  have hb (j : Fin k) : NeZero (b j) := ⟨(Nat.pos_of_mul_pos_left (h j ▸ hn j : 0 < a j*b j)).ne'⟩
  have he : n = fun j => a j*b j := funext h
  subst n
  letI := ha
  letI := hb
  let F : ((∀ j, ZMod (a j)) × (∀ j, ZMod (b j))) → (∀ j, ZMod (a j*b j)) :=
    fun p j => mixedDigit (p.1 j) (p.2 j)
  have hF : Function.Bijective F := by
    apply (Fintype.bijective_iff_surjective_and_card F).mpr
    constructor
    · intro z
      choose x u hu using fun j => mixed_surjective (z j)
      exact ⟨(x,u),funext hu⟩
    · simp only [Fintype.card_prod,Fintype.card_pi,ZMod.card,Finset.prod_mul_distrib]
  refine ⟨k,a,b,ha,hb,(Equiv.ofBijective F hF).trans σ.symm.toEquiv,?_,?_⟩
  · simpa only [Fintype.card_pi,ZMod.card] using hprod
  · intro x y u v
    change σ.symm (F (x,u)) + σ.symm (F (y,v)) = σ.symm (F _)
    rw [← map_add]
    apply congrArg σ.symm
    funext j
    exact mixed_carry (x j) (y j) (u j) (v j)

end TongWorld.ArithmeticCuts
