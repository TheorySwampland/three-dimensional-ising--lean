module

public import UniqueCFT.Geometry.Kelvin.BallAt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! After subtracting a small height derivative, normalize the
supporting normal. A fixed positive margin on the transverse
direction and a uniform quadratic constant survive the normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Set Filter
open scoped Topology

variable {A : Set ℂ} {n v x e : ℂ} {b D : ℝ}

theorem normalize_shift (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (hb : b ∈ Ioc 0 1)
    (hc : b ≤ dot n e) (hv : ‖v‖ ≤ b/4) (hD : 0 < D) (hx : x ∉ A)
    (hu : ∀ᶠ y in 𝓝 x, (y ∈ A → dot n (y-x) - dot v (y-x) ≤ D*‖y-x‖^2) ∧
      (y ∉ A → -(D*‖y-x‖^2) ≤ dot n (y-x) - dot v (y-x))) :
    ∃ m, QuadraticAt A x m (16*D) ∧ b/2 ≤ dot m e := by
  let r := ‖n-v‖
  have hr : 1/2 ≤ r := by
    unfold r
    linarith only [norm_sub_norm_le n v,hv,hb.2,hn]
  have hl : r ≤ 3/2 := by
    unfold r
    linarith only [norm_sub_le n v,hv,hb.2,hn]
  have hp : 0 < r := by linarith only [hr]
  let m := r⁻¹ • (n-v)
  have hm : ‖m‖ = 1 := by
    rw [show m = r⁻¹ • (n-v) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hp.ne'
  have hd (z : ℂ) : dot m z = (dot n z - dot v z)/r := by
    rw [show m = r⁻¹ • (n-v) from rfl,dot_smul_left,dot_sub_left,div_eq_inv_mul]
  refine ⟨m,⟨hm,by positivity,?_⟩,?_⟩
  · filter_upwards [hu] with y hy
    have ha : 2*D*‖y-x‖^2 ≤ 16*D*‖y-x‖^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hD]) (sq_nonneg _)
    have hk : D*‖y-x‖^2 ≤ (2*D*‖y-x‖^2)*r := by
      linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hD.le (sq_nonneg ‖y-x‖))]
    rw [hd]
    constructor
    · intro hh
      by_contra hy'
      have hw := (div_lt_iff₀ hp).mp hh
      linarith only [hw,hy.2 hy',hk,mul_le_mul_of_nonneg_right ha hp.le]
    intro hy'
    have hn : y ≠ x := fun h => hx (h ▸ hy')
    have hq := mul_pos hD (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
    apply lt_of_le_of_lt ((div_le_iff₀ hp).mpr ((hy.1 hy').trans hk))
    linarith only [hq]
  rw [hd,le_div_iff₀ hp]
  have hw := (le_abs_self _).trans (dot_bound v e)
  rw [he,mul_one] at hw
  linarith only [mul_le_mul_of_nonneg_left hl hb.1.le,hc,hv,hw]

end UniqueCFT.Geometry.Kelvin
end
