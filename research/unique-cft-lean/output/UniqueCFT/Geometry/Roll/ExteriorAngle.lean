module

public import UniqueCFT.Geometry.Roll.ExteriorCircle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The new center lies on a ray meeting the orbit at an earlier
positive angle. The distance to that meeting point is strictly less
than the loss in radius. This includes the closing cap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Real Metric

variable {d θ x : ℝ} {z : ℂ}

theorem center_re_neg (hd : 0 < d) (ht : θ ∈ Ioo 0 π) : (center d θ).re < 0 :=
  neg_neg_of_pos (mul_pos hd (sin_pos_of_pos_of_lt_pi ht.1 ht.2))

theorem center_im_pos (hd : 0 < d) (ht : θ ∈ Ioo 0 π) : 0 < (center d θ).im := by
  apply mul_pos hd
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  by_contra! h
  have hc : 1 ≤ cos θ := by linarith only [h]
  linarith only [pow_le_pow_left₀ zero_le_one hc 2,sq_pos_of_pos hs,sin_sq_add_cos_sq θ]

private theorem angle_exists (hd : 0 < d) (ht : θ ∈ Ioo 0 π)
    (hy : 0 < z.im) (he : z.im*(1+cos θ)+z.re*sin θ ≤ 0) :
    ∃ φ ∈ Ioc 0 θ, ∃ l : ℝ, 0 < l ∧ z = l • center d φ := by
  let F (v : ℝ) := z.im*(1+cos v)+z.re*sin v
  have hc : Continuous F := by unfold F; fun_prop
  have h₀ : 0 < F 0 := by simp only [F,sin_zero,cos_zero,mul_zero,add_zero]; positivity
  obtain ⟨φ,hφ,hφ'⟩ := isPreconnected_Icc.intermediate_value
    (right_mem_Icc.mpr ht.1.le) (left_mem_Icc.mpr ht.1.le) hc.continuousOn
    (show (0:ℝ) ∈ Icc (F θ) (F 0) from ⟨he,h₀.le⟩)
  have hp : 0 < φ := hφ.1.lt_of_ne fun h => h₀.ne (hφ'.symm.trans (congrArg F h.symm))
  have ha : φ ∈ Ioo 0 π := ⟨hp,hφ.2.trans_lt ht.2⟩
  have hs := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hi := center_im_pos hd ha
  let l := z.im/(center d φ).im
  have hh : l * (center d φ).im = z.im := div_mul_cancel₀ _ hi.ne'
  refine ⟨φ,⟨hp,hφ.2⟩,l,div_pos hy hi,?_⟩
  apply Complex.ext
  · rw [Complex.smul_re,smul_eq_mul]
    apply mul_right_cancel₀ hs.ne'
    unfold F at hφ'
    rw [← hh] at hφ'
    simp only [center] at hφ' ⊢
    linarith only [hφ',congrArg (fun a => l*d*a) (sin_sq_add_cos_sq φ)]
  · rw [Complex.smul_im,smul_eq_mul,hh]

theorem shifted_angle (hd : 0 < d) (ht : θ ∈ Ioo 0 π) (hx : x ∈ Ioo 0 1) :
    ∃ φ ∈ Ioc 0 θ, ∃ l : ℝ, 0 < l ∧ shifted x (center d θ) = l • center d φ := by
  have hu := unit_gap (show |x| < 1 by rw [abs_of_pos hx.1]; exact hx.2)
  apply angle_exists hd ht (mul_pos hu (center_im_pos hd ht))
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hc : (center d θ).im*(1+cos θ) = d*(sin θ)^2 := by
    simp only [center]
    linarith only [congrArg (fun a => d*a) (sin_sq_add_cos_sq θ)]
  simp only [shifted]
  rw [mul_assoc,hc,show (center d θ).re = -(d*sin θ) from rfl]
  linarith only [mul_nonneg (mul_nonneg hx.1.le (sq_nonneg ‖center d θ‖)) hs.le,
    mul_nonneg (mul_nonneg (sq_nonneg x) hd.le) (sq_nonneg (sin θ))]

private theorem ray_distance {D a l : ℝ} {v : ℂ} (ha : 0 < a) (hD : 0 < D)
    (hl : 0 < l) (hv : ‖v‖^2 = 2*d*v.im)
    (he : ‖l • v‖^2 = 2*d*(l • v).im*D + a^2) :
    dist (l • v) (D • v) < a := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Complex.smul_im,smul_eq_mul] at he
  have hh : (l-D)*(l*‖v‖^2) = a^2 := by
    rw [hv] at he ⊢
    linarith only [he]
  have hq : 0 < (l-D)*(l*‖v‖^2) := (sq_pos_of_pos ha).trans_eq hh.symm
  have hn : 0 < l-D := pos_of_mul_pos_left hq (mul_nonneg hl.le (sq_nonneg _))
  have hv' := pos_of_mul_pos_right hq hn.le
  have hp : 0 < ‖v‖^2 := pos_of_mul_pos_right hv' hl.le
  rw [← sq_lt_sq₀ dist_nonneg ha.le,dist_eq_norm,← sub_smul,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs]
  linarith only [hh,mul_pos (mul_pos hn hD) hp]

theorem inverse_disk (hd : 0 < d) (ht : θ ∈ Ioo 0 π) (hx : x ∈ Ioo 0 1)
    (hz : dist z (center d θ) ≤ 1) (h : (1+(-x:ℝ)*z : ℂ) ≠ 0) :
    ∃ φ ∈ Ioc 0 θ, dist (g (-x) z) (center d φ) < 1 := by
  obtain ⟨φ,hφ,l,hl,he⟩ := shifted_angle hd ht hx
  have hc := center_re_neg hd ht
  have hp := weight_pos hx hc
  have hs := shifted_orbit x d θ
  dsimp only at hs
  rw [he] at hs
  have hu := ray_distance (sub_pos.mpr (weight_lt hx.1 hc)) hp hl (center_sq d φ) hs
  rw [← he] at hu
  have hh := (dist_triangle (weight x (center d θ) • g (-x) z) _
    (weight x (center d θ) • center d φ)).trans_lt
    (add_lt_add_of_le_of_lt (shifted_ball hx hc hz h) hu)
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp,← dist_eq_norm] at hh
  exact ⟨φ,hφ,lt_of_mul_lt_mul_left (by rw [mul_one]; linarith only [hh]) hp.le⟩

end UniqueCFT.Geometry.Roll
end
