import TongWorld.BinaryOddLower

/-! # Rigidity near the minimum energy of three incident binary faces -/

namespace TongWorld.ArithmeticCuts

/-- The ratio 7:4 leaves slack at both kinds of off-support vertex
when the three inequalities are added. -/
private theorem triangle_face {x y u v D : ℤ} (h : D ≤ |x*y-u*v|) :
    56*D ≤ 28*(x^2+y^2)+49*u^2+16*v^2 := by
  rcases le_abs.mp h with h|h
  · nlinarith only [h,sq_nonneg (x-y),sq_nonneg (7*u+4*v)]
  · nlinarith only [h,sq_nonneg (x+y),sq_nonneg (7*u-4*v)]

/-- If only one entry can be large, divisibility forces a zero minor. -/
private theorem triangle_small {x u v t D : ℤ} (hx : x^2 < 4*D)
    (hs : 10*(u^2+v^2+t^2) < D) (h : D ∣ x*u-v*t) :
    x*u-v*t = 0 := by
  by_contra hne
  have hl := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr h)
  rcases le_abs.mp hl with hl|hl
  · nlinarith only [hl,hx,hs,sq_nonneg (x-4*u),sq_nonneg (v+t),
      sq_nonneg v,sq_nonneg t,sq_nonneg x]
  · nlinarith only [hl,hx,hs,sq_nonneg (x+4*u),sq_nonneg (v-t),
      sq_nonneg v,sq_nonneg t,sq_nonneg x]

/-- Two vanishing minors form a linear system with a nonzero determinant. -/
private theorem triangle_pair {x y w Y Z W D : ℤ} (hd : 0 < D)
    (h : D ≤ |x*y-Z*W|) (ha : x*w-Y*Z = 0) (hb : y*Y-w*W = 0) :
    w = 0 ∧ Y = 0 := by
  have hn := abs_pos.mp (hd.trans_le h)
  constructor
  · apply (mul_eq_zero.mp (show w*(x*y-Z*W) = 0 by
      linear_combination y*ha + Z*hb)).resolve_right hn
  · apply (mul_eq_zero.mp (show Y*(x*y-Z*W) = 0 by
      linear_combination W*ha + x*hb)).resolve_right hn

private theorem triangle_product {x y D : ℤ} (hd : 0 < D)
    (h : D ≤ |x*y|) (hdvd : D ∣ x*y) (he : x^2+y^2 < 4*D) :
    |x*y| = D := by
  have hu : |x*y| < 2*D := by
    apply abs_lt.mpr
    constructor
    · nlinarith only [he,sq_nonneg (x+y)]
    · nlinarith only [he,sq_nonneg (x-y)]
  obtain ⟨k,hk⟩ := (dvd_abs _ _).mpr hdvd
  rw [hk] at h hu ⊢
  have hlo : 1 ≤ k := (le_mul_iff_one_le_right hd).mp h
  have hhi : k < 2 := lt_of_mul_lt_mul_left (by rwa [mul_comm D 2]) hd.le
  rw [show k = 1 by omega, mul_one]

private theorem triangle_square {x y z D : ℤ} (hd : 0 < D)
    (hxy : |x*y| = D) (hxz : |x*z| = D) (hyz : |y*z| = D) : x^2 = D := by
  apply mul_right_cancel₀ hd.ne'
  calc
    x^2 * D = |x^2 * (y*z)| := by rw [abs_mul,abs_of_nonneg (sq_nonneg x),hyz]
    _ = |x*y| * |x*z| := by rw [← abs_mul]; congr 1; ring
    _ = D * D := by rw [hxy,hxz]

/-- Three large incident minors and the remaining divisibilities determine
the exact support on the occupied vertices and force a square denominator. -/
theorem binary_triangle {x y z w X Y Z W D : ℤ} (hd : 0 < D)
    (hE : 100*(x^2+y^2+z^2+w^2+X^2+Y^2+Z^2+W^2) < 301*D)
    (hxy : D ≤ |x*y-Z*W|) (hxz : D ≤ |x*z-Y*W|) (hyz : D ≤ |y*z-X*W|)
    (dxy : D ∣ x*y-Z*W) (dxz : D ∣ x*z-Y*W) (dyz : D ∣ y*z-X*W)
    (dxw : D ∣ x*w-Y*Z) (dyw : D ∣ y*w-X*Z) (dzw : D ∣ z*w-X*Y)
    (dX : D ∣ x*X-w*W) (dY : D ∣ y*Y-w*W) (dZ : D ∣ z*Z-w*W) :
    w=0 ∧ X=0 ∧ Y=0 ∧ Z=0 ∧ x^2=D ∧ y^2=D ∧ z^2=D := by
  have hs : 10*(w^2+X^2+Y^2+Z^2+W^2) < D := by
    linarith only [hd,hE,triangle_face hxy,triangle_face hxz,triangle_face hyz,
      sq_nonneg w,sq_nonneg W]
  have hb : x^2+y^2+z^2 < 4*D := by
    linarith only [hd,hE,sq_nonneg w,sq_nonneg X,sq_nonneg Y,sq_nonneg Z,sq_nonneg W]
  have hx : x^2 < 4*D := by linarith only [hb,sq_nonneg y,sq_nonneg z]
  have hy : y^2 < 4*D := by linarith only [hb,sq_nonneg x,sq_nonneg z]
  have hz : z^2 < 4*D := by linarith only [hb,sq_nonneg x,sq_nonneg y]
  obtain ⟨hw,hY⟩ := triangle_pair hd hxy
    (triangle_small hx (by linarith only [hs,sq_nonneg X,sq_nonneg W]) dxw)
    (triangle_small hy (by linarith only [hs,sq_nonneg X,sq_nonneg Z]) dY)
  rw [mul_comm X Z] at dyw
  have hZ := (triangle_pair hd hyz
    (triangle_small hy (by linarith only [hs,sq_nonneg Y,sq_nonneg W]) dyw)
    (triangle_small hz (by linarith only [hs,sq_nonneg X,sq_nonneg Y]) dZ)).2
  have hX := (triangle_pair hd (show D ≤ |z*x-Y*W| by rwa [mul_comm z x])
    (triangle_small hz (by linarith only [hs,sq_nonneg Z,sq_nonneg W]) dzw)
    (triangle_small hx (by linarith only [hs,sq_nonneg Y,sq_nonneg Z]) dX)).2
  refine ⟨hw,hX,hY,hZ,?_⟩
  simp only [hX,hY,hZ,zero_mul,sub_zero] at hxy hxz hyz dxy dxz dyz
  have a := triangle_product hd hxy dxy (by linarith only [hb,sq_nonneg z])
  have b := triangle_product hd hxz dxz (by linarith only [hb,sq_nonneg y])
  have c := triangle_product hd hyz dyz (by linarith only [hb,sq_nonneg x])
  refine ⟨triangle_square hd a b c, triangle_square hd ?_ c b, triangle_square hd ?_ ?_ a⟩
  · rwa [mul_comm y x]
  · rwa [mul_comm z x]
  · rwa [mul_comm z y]

end TongWorld.ArithmeticCuts
