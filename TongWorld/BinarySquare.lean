import TongWorld.BinaryTriangle
import TongWorld.BinaryCorner

/-! # Square denominators near the sharp binary energy bound -/

namespace TongWorld.ArithmeticCuts

variable {m d : ℕ} {ε : ℝ}

private theorem centered_square (hm : Even m) (hd : Odd d) (hd' : 1 < d)
    (hc : Nat.Coprime d m) (F G : BinaryEntry → ℤ) (a b c : Fin 2 → ℤ)
    (h : ∀ i j k, (d:ℤ)*((if i+j=k then 1 else 0) - (m:ℤ)*G (i,j,k)) - F (i,j,k)
      = a i*b j*c k)
    (he : 100*(∑ s, F s^2) < 301*(d:ℤ))
    (hp : F (0,1,1)%2 = F (1,0,1)%2) (hq : F (0,1,1)%2 = F (1,1,0)%2) :
    ∃ t : ℤ, t^2=(d:ℤ) ∧ t ≡ 1 [ZMOD (m:ℤ)] ∧ 3*(d:ℤ)+(m:ℤ)^2 ≤ ∑ s, F s^2 := by
  let A : BinaryEntry → ℤ := fun x => a x.1*b x.2.1*c x.2.2
  let U : BinaryEntry → ℤ := fun s => (if s.1+s.2.1=s.2.2 then 1 else 0) - (m:ℤ)*G s
  have e (s : BinaryEntry) : A s = (d:ℤ)*U s - F s := (h _ _ _).symm
  have minor (x y u v : BinaryEntry) (ha : A x*A y = A u*A v) :
      (d:ℤ) ∣ F x*F y-F u*F v := by
    rw [e,e,e,e] at ha
    refine ⟨U x*F y+F x*U y-U u*F v-F u*U v+(d:ℤ)*(U u*U v-U x*U y),?_⟩
    linear_combination ha
  have face (x y u : BinaryEntry) (hx : x.1+x.2.1=x.2.2) (hy : y.1+y.2.1=y.2.2)
      (hu : u.1+u.2.1≠u.2.2) (ha : A x*A y = A u*A (1,1,1)) (hp : F x%2=F y%2) :
      (d:ℤ) ≤ |F x*F y-F u*F (1,1,1)| := by
    rw [e,e,e,e] at ha
    simp only [U,hx,hy,hu,if_true,if_false,show (1:Fin 2)+1≠1 by decide] at ha
    exact binary_face_det hm hd ha hp
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two] at he ⊢
  have eq := binary_triangle (D := (d:ℤ)) (by omega)
    (x := F (0,1,1)) (y := F (1,0,1)) (z := F (1,1,0)) (w := F (0,0,0))
    (X := F (1,0,0)) (Y := F (0,1,0)) (Z := F (0,0,1)) (W := F (1,1,1))
    (by linarith only [he])
    (face _ _ _ (by decide) (by decide) (by decide) (by simp only [A]; ring) hp)
    (face _ _ _ (by decide) (by decide) (by decide) (by simp only [A]; ring) hq)
    (face _ _ _ (by decide) (by decide) (by decide) (by simp only [A]; ring) (hp.symm.trans hq))
    (minor _ _ _ _ (by simp only [A]; ring)) (minor _ _ _ _ (by simp only [A]; ring))
    (minor _ _ _ _ (by simp only [A]; ring)) (minor _ _ _ _ (by simp only [A]; ring))
    (minor _ _ _ _ (by simp only [A]; ring)) (minor _ _ _ _ (by simp only [A]; ring))
    (minor _ _ _ _ (by simp only [A]; ring)) (minor _ _ _ _ (by simp only [A]; ring))
    (minor _ _ _ _ (by simp only [A]; ring))
  obtain ⟨hw,hi,hj,hk,hx,hy,hz⟩ := eq
  obtain ⟨t,ht,hr,hW⟩ := binary_corner hd' hc F G a b c h hw hi hj hk hx hy hz
  refine ⟨t,ht,hr,?_⟩
  rw [hw,hi,hj,hk,hx,hy,hz]
  linarith only [hW]

/-- Low integral energy at even modulus forces a square and at least
m² extra energy. The translation preserves both the tensor and the norm. -/
theorem binary_square_energy (hm : Even m) (hd : 1 < d) (hc : Nat.Coprime d m)
    (F G : BinaryEntry → ℤ) (a b c : Fin 2 → ℤ)
    (h : ∀ i j k, (d:ℤ)*((if i+j=k then 1 else 0) - (m:ℤ)*G (i,j,k)) - F (i,j,k)
      = a i*b j*c k)
    (he : 100*(∑ s, F s^2) < 301*(d:ℤ)) :
    ∃ t : ℤ, t^2=(d:ℤ) ∧ t ≡ 1 [ZMOD (m:ℤ)] ∧ 3*(d:ℤ)+(m:ℤ)^2 ≤ ∑ s, F s^2 := by
  have ho := (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp hm) hc).odd_of_right
  obtain ⟨p,q,hp,hq⟩ := (binary_parity hm ho F G a b c h).2.resolve_left (by omega)
  let f : Equiv.Perm BinaryEntry := (Equiv.addLeft p).prodCongr
    ((Equiv.addLeft q).prodCongr (Equiv.addLeft (p+q)))
  have hen : ∑ s, (F ∘ f) s ^ 2 = ∑ s, F s ^ 2 := Equiv.sum_comp f (fun s => F s^2)
  rw [← hen] at he ⊢
  apply centered_square hm ho hd hc (F ∘ f) (G ∘ f)
    (fun i => a (p+i)) (fun j => b (q+j)) (fun k => c (p+q+k)) _ he
  · simpa [f] using hp
  · simpa [f] using hq
  · intro i j k
    have hiff : p+i+(q+j) = p+q+k ↔ i+j=k := by rw [add_add_add_comm,add_right_inj]
    simpa only [hiff] using h (p+i) (q+j) (p+q+k)

end TongWorld.ArithmeticCuts
