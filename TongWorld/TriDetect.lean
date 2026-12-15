import TongWorld.TriProfile
import Mathlib.Algebra.Field.ZMod

/-! # Evaluating a split tensor on kernel vectors with prescribed leading orders -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix

variable {n : ℕ} {K : Type*}

def turn (T : Table n K) : Table n K := fun i j k => T k i j

def flat (T : Table n K) : Matrix (Fin n) (Fin n × Fin n) K :=
  Matrix.of fun i jk => T i jk.1 jk.2

variable [Field K]

noncomputable def orders (T : Table n K) : Fin n → Prop :=
  Pivot (LinearMap.ker (flat T).vecMulLinear)

def eval3 (T : Table n K) (x y z : Fin n → K) :=
  ∑ i, ∑ j, ∑ k, x i * y j * z k * T i j k

def Splits (A B : Table n K) : Prop :=
  ∀ i j k, A i j k + B i j k = if i.val+j.val+k.val+1=n then 1 else 0

variable {A B : Table n K}

theorem Splits.turn (h : Splits A B) : Splits (turn A) (turn B) := by
  intro i j k
  unfold TriCut.turn
  rw [h]
  exact if_congr (by omega) rfl rfl

theorem Splits.flip (h : Splits A B) : Splits B A := by
  intro i j k
  rw [add_comm,h]

private theorem eval_turn (T : Table n K) (x y z : Fin n → K) :
    eval3 T x y z = eval3 (turn T) y z x := by
  unfold eval3 turn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ac_rfl

private theorem eval_zero {x : Fin n → K} (hx : x ᵥ* flat A = 0) (y z : Fin n → K) :
    eval3 A x y z = 0 := by
  have h (j k) : ∑ i, x i * A i j k = 0 := congrFun hx (j,k)
  rw [eval_turn]
  unfold eval3 turn
  simp only [mul_assoc,← Finset.mul_sum,h,mul_zero,Finset.sum_const_zero]

private theorem eval_leads {i j k : Fin n} (h : Splits A B)
    {x y z : Fin n → K} (hx : Leads x i) (hy : Leads y j) (hz : Leads z k)
    (hu : eval3 A x y z = 0) :
    (i.val+j.val+k.val+1=n → eval3 B x y z ≠ 0) ∧
    (n ≤ i.val+j.val+k.val → eval3 B x y z = 0) := by
  let f (a b c : Fin n) := x a * y b * z c * (A a b c+B a b c)
  have he : eval3 B x y z = ∑ a, ∑ b, ∑ c, f a b c := by
    simpa only [eval3,f,mul_add,Finset.sum_add_distrib] using
      (show eval3 B x y z = eval3 A x y z + eval3 B x y z by rw [hu,zero_add])
  have h0 (a b c : Fin n) (ht : n ≤ i.val+j.val+k.val+1)
      (h' : a ≠ i ∨ b ≠ j ∨ c ≠ k) : f a b c = 0 := by
    by_cases ha : a < i
    · simp [f,hx.2 _ ha]
    by_cases hb : b < j
    · simp [f,hy.2 _ hb]
    by_cases hc : c < k
    · simp [f,hz.2 _ hc]
    simp [f,h a b c,show a.val+b.val+c.val+1 ≠ n by omega]
  have hab (ht : n ≤ i.val+j.val+k.val+1) : eval3 B x y z = f i j k := by
    rw [he,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · exact Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
          (fun c _ hc => h0 _ _ c ht (.inr (.inr hc)))
      · exact fun b _ hb => Finset.sum_eq_zero (fun c _ => h0 _ b c ht (.inr (.inl hb)))
    · exact fun a _ ha => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => h0 a b c ht (.inl ha)
  constructor
  · intro ht
    rw [hab ht.ge]
    simp [f,h i j k,ht,hx.1,hy.1,hz.1]
  · intro ht
    rw [hab (by omega)]
    simp [f,h i j k,show i.val+j.val+k.val+1 ≠ n by omega]

private theorem delta (i : Fin n) : Leads (fun j => if j=i then (1:K) else 0) i :=
  ⟨by simp,fun j hj => if_neg (ne_of_lt hj)⟩

private theorem cross (h : Splits A B) {i j : Fin n} (hi : orders A i)
    (hj : orders (turn B) j) : n ≤ i.val+j.val := by
  by_contra! hlt
  let k : Fin n := ⟨n-1-i.val-j.val,by omega⟩
  obtain ⟨x,hx,hx'⟩ := hi
  obtain ⟨y,hy,hy'⟩ := hj
  have hh := (eval_leads h hx' hy' (delta k) (eval_zero hx _ _)).1
    (by unfold k; simp; omega)
  exact hh ((eval_turn _ _ _ _).trans (eval_zero hy _ _))

theorem order_pair {A B : Table 8 K} (h : Splits A B)
    (ha : (flat A).rank ≤ 5) (hb : (flat B).rank ≤ 6) : Profile (orders A) (orders B) := by
  apply kernel_profile _ _ ha hb
  intro x hx hy
  funext i
  have he : ∑ j, x j * (A j i.rev 0 + B j i.rev 0) = 0 := by
    simp only [mul_add,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (congrFun hx (i.rev,0)) (congrFun hy (i.rev,0))).trans (zero_add _)
  have hiff (j : Fin 8) : j.val+i.rev.val+(0 : Fin 8).val+1=8 ↔ j=i := by
    rw [Fin.val_rev,Fin.val_zero]
    omega
  unfold Splits at h
  simp only [h,hiff,mul_ite,mul_one,mul_zero] at he
  simpa using he

private theorem adapt (A : Table n K) :
    ∃ X : Fin n → Fin n → K, ∀ i, Leads (X i) i ∧ (orders A i → X i ᵥ* flat A = 0) := by
  classical
  suffices h : ∀ i, ∃ x : Fin n → K, Leads x i ∧ (orders A i → x ᵥ* flat A = 0) by
    choose X hX using h
    exact ⟨X,hX⟩
  intro i
  by_cases hi : orders A i
  · obtain ⟨x,hx,hx'⟩ := hi
    exact ⟨x,hx',fun _ => hx⟩
  · exact ⟨_,delta i,fun h => (hi h).elim⟩

private theorem visible_split (h : Splits A B) :
    ∃ X Y Z : Fin n → Fin n → K,
      Visible (fun i j k => eval3 B (X i) (Y j) (Z k))
        (orders A) (orders (turn A)) (orders (turn (turn A))) := by
  obtain ⟨X,hX⟩ := adapt A
  obtain ⟨Y,hY⟩ := adapt (turn A)
  obtain ⟨Z,hZ⟩ := adapt (turn (turn A))
  refine ⟨X,Y,Z,fun i j k hk => eval_leads h (hX i).1 (hY j).1 (hZ k).1 ?_⟩
  rcases hk with hi|hj|hk
  · exact eval_zero ((hX i).2 hi) _ _
  · rw [eval_turn]
    exact eval_zero ((hY j).2 hj) _ _
  · rw [eval_turn,eval_turn]
    exact eval_zero ((hZ k).2 hk) _ _

def Detected (m : ℕ) (T : Table n K) : Prop :=
  ∃ (X Y Z : Fin n → Fin n → K) (s : Fin 3 → Fin n) (u v : Arm n m),
    (test s (fun i j k => eval3 T (X i) (Y j) (Z k)) u v).det ≠ 0

private theorem detect {A B : Table 8 K} {m : ℕ} (h : Splits A B)
    (hw : Witness m (orders A) (orders (turn A)) (orders (turn (turn A)))) :
    Detected m B := by
  obtain ⟨X,Y,Z,hv⟩ := visible_split h
  obtain ⟨s,u,v,h₁,h₂,h₃⟩ := hw
  exact ⟨X,Y,Z,s,u,v,test_unit hv h₁ h₂ h₃⟩

/-- Three mode ranks at most five and six force a twelve- or
fourteen-row Koszul minor. Only the leading entries of selected
kernel vectors are used to locate the pivots. -/
theorem eight_detect {A B : Table 8 K} (h : Splits A B)
    (ha : (flat A).rank ≤ 5) (hb : (flat B).rank ≤ 6)
    (ha' : (flat (turn A)).rank ≤ 5) (hb' : (flat (turn B)).rank ≤ 6)
    (ha'' : (flat (turn (turn A))).rank ≤ 5) (hb'' : (flat (turn (turn B))).rank ≤ 6) :
    Detected 6 A ∨ Detected 7 B ∨ Detected 7 (turn B) ∨ Detected 7 (turn (turn B)) := by
  have hxy : Cross (orders A) (orders (turn B)) := fun _ _ => cross h
  have hxz : Cross (orders A) (orders (turn (turn B))) := by
    intro i j hi hj
    rw [add_comm]
    exact cross h.flip.turn.turn hj hi
  have hyx : Cross (orders (turn A)) (orders B) := by
    intro i j hi hj
    rw [add_comm]
    exact cross h.flip hj hi
  have hyz : Cross (orders (turn A)) (orders (turn (turn B))) := fun _ _ => cross h.turn
  have hzx : Cross (orders (turn (turn A))) (orders B) := fun _ _ => cross h.turn.turn
  have hzy : Cross (orders (turn (turn A))) (orders (turn B)) := by
    intro i j hi hj
    rw [add_comm]
    exact cross h.flip.turn hj hi
  rcases select_witness (order_pair h ha hb) (order_pair h.turn ha' hb')
    (order_pair h.turn.turn ha'' hb'') hxy hxz hyx hyz hzx hzy with w|w|w|w
  · exact .inl (detect h.flip w)
  · exact .inr (.inl (detect h w))
  · exact .inr (.inr (.inl (detect h.turn w)))
  · exact .inr (.inr (.inr (detect h.turn.turn w)))

end TongWorld.ArithmeticCuts.TriCut
