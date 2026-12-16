module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform strict spacelike separation of a pair of swept points.
The discriminant contains the sharp drift error multiplied by the
squared length of the original chord. A chord estimate absorbs this
term without differentiating the semicircle at its endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

variable {R K u v x y k e : ℝ}

private theorem width_product_eq (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxu : x^2+u^2=R^2) (hyv : y^2+v^2=R^2) :
    |y-x| * (x+y) = |v-u| * |v+u| := by
  rw [← abs_of_nonneg (add_nonneg hx hy), ← abs_mul, ← abs_mul,
    show (y-x)*(x+y) = -((v-u)*(v+u)) by linarith only [hxu, hyv], abs_neg]

theorem arm_width_product (hu : |u| ≤ R) (hv : |v| ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxu : x^2+u^2=R^2) (hyv : y^2+v^2=R^2) :
    |y-x| * (x+y) ≤ 2*R*|v-u| := by
  rw [width_product_eq hx hy hxu hyv, mul_comm (2*R), two_mul]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hv hu)) (abs_nonneg _)

private theorem chord_sq_le (hu : |u| ≤ R) (hv : |v| ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxu : x^2+u^2=R^2) (hyv : y^2+v^2=R^2) :
    (v-u)^2 + (y-x)^2 ≤ 2*R*|v-u| := by
  have h : |v-u| + |v+u| ≤ 2*R := by
    rw [abs_le] at hu hv
    rcases le_total (v-u) 0 with h | h <;>
      rcases le_total (v+u) 0 with h' | h' <;>
      simp only [abs_of_nonpos, abs_of_nonneg, h, h'] <;> linarith
  have hm : |y-x| ≤ x+y := abs_le.mpr ⟨by linarith, by linarith⟩
  have hh := mul_le_mul_of_nonneg_left hm (abs_nonneg (y-x))
  rw [← sq, sq_abs, width_product_eq hx hy hxu hyv] at hh
  rw [mul_comm (2*R)]
  refine (add_le_add le_rfl hh).trans ?_
  rw [← sq_abs (v-u), sq, ← mul_add]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

private theorem discriminant_identity (hxu : x^2+u^2=R^2) (hyv : y^2+v^2=R^2)
    (k e : ℝ) :
    ((1+k*u)*(1+k*v)-e*(v-u)) * ((v-u)^2+(y-x)^2) -
      (y*(1+k*u)-x*(1+k*v))^2 =
    (1-k^2*R^2)*(v-u)^2 - e*(v-u)*((v-u)^2+(y-x)^2) := by
  linear_combination k*(v-u)*(1+k*u)*hyv - k*(v-u)*(1+k*v)*hxu

private theorem discriminant_lower (hR : 0 < R) (hK : 0 < K)
    (hk : K*R < 1) (hu : |u| ≤ R) (hv : |v| ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxu : x^2+u^2=R^2) (hyv : y^2+v^2=R^2) (he : k^2 + 2*K*|e| ≤ K^2) :
    (1-K*R)*(v-u)^2 ≤
      ((1+k*u)*(1+k*v)-e*(v-u)) * ((v-u)^2+(y-x)^2) -
        (y*(1+k*u)-x*(1+k*v))^2 := by
  rw [discriminant_identity hxu hyv]
  have hd : k^2*R^2 + 2*R*|e| ≤ K*R := by
    apply le_of_mul_le_mul_left _ hK
    linarith only [mul_le_mul_of_nonneg_right he hR.le,
      mul_le_mul_of_nonneg_left hk.le (mul_nonneg (sq_nonneg k) hR.le)]
  have hl := mul_le_mul (le_abs_self (e*(v-u))) (chord_sq_le hu hv hx hy hxu hyv)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (abs_nonneg _)
  rw [abs_mul, show |e| * |v-u| * (2*R*|v-u|) = 2*R*|e| * (v-u)^2 by
    rw [← sq_abs (v-u)]; ring] at hl
  linarith only [hl, mul_le_mul_of_nonneg_right hd (sq_nonneg (v-u))]

private theorem leading_upper (hK : 0 < K) (hk : K*R < 1)
    (hu : |u| ≤ R) (hv : |v| ≤ R) (hκ : |k| ≤ K) (he : k^2 + 2*K*|e| ≤ K^2) :
    (1+k*u)*(1+k*v)-e*(v-u) ≤ 6 := by
  have hb (t : ℝ) (ht : |t| ≤ R) : 0 ≤ 1+k*t ∧ 1+k*t ≤ 2 := by
    have hz := abs_le.mp ((abs_mul k t).trans_le
      ((mul_le_mul hκ ht (abs_nonneg _) hK.le).trans hk.le))
    constructor <;> linarith
  have h₁ := mul_le_mul (hb u hu).2 (hb v hv).2 (hb v hv).1 zero_le_two
  have h₂ : |e| ≤ K := by
    apply le_of_mul_le_mul_left _ hK
    linarith only [he, sq_nonneg K, sq_nonneg k]
  have h₃ : |v-u| ≤ 2*R := (abs_sub _ _).trans ((add_le_add hv hu).trans_eq (two_mul _).symm)
  have h₄ := (abs_mul e (v-u)).trans_le (mul_le_mul h₂ h₃ (abs_nonneg _) hK.le)
  linarith only [h₁,(abs_le.mp h₄).1,hk]

theorem arm_quadratic (hR : 0 < R) (hK : 0 < K) (hk : K*R < 1)
    (hu : |u| ≤ R) (hv : |v| ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxu : x^2+u^2=R^2) (hyv : y^2+v^2=R^2)
    (hκ : |k| ≤ K) (he : k^2 + 2*K*|e| ≤ K^2) (D : ℝ) :
    (1-K*R)*(v-u)^2 ≤ 6*((v-u)^2 + (y-x)^2 + 2*(y*(1+k*u)-x*(1+k*v))*D +
      ((1+k*u)*(1+k*v)-e*(v-u))*D^2) := by
  by_cases hz : v = u
  · subst v
    have hxy : y = x := by nlinarith only [hxu,hyv,hx,hy]
    subst y
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero,
      zero_add, sub_zero, ← sq]
    positivity
  let M := (v-u)^2 + (y-x)^2
  let A := (1+k*u)*(1+k*v)-e*(v-u)
  let B := y*(1+k*u)-x*(1+k*v)
  let S := M + 2*B*D + A*D^2
  have hd : (1-K*R)*(v-u)^2 ≤ A*M-B^2 :=
    discriminant_lower hR hK hk hu hv hx hy hxu hyv he
  have hp := mul_pos (sub_pos.mpr hk) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))
  have hA : 0 < A := by
    by_contra! ha
    have hm : 0 ≤ M := by unfold M; positivity
    linarith only [hp,hd,sq_nonneg B,mul_nonpos_of_nonpos_of_nonneg ha hm]
  have hl : (1-K*R)*(v-u)^2 ≤ A*S := by
    unfold S
    linarith only [hd, sq_nonneg (A*D+B)]
  have hs : 0 ≤ S := nonneg_of_mul_nonneg_right (hp.le.trans hl) hA
  exact hl.trans (mul_le_mul_of_nonneg_right (leading_upper hK hk hu hv hκ he) hs)

end UniqueCFT.Geometry.Pulse
end
