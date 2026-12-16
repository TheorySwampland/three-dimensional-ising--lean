module

public import UniqueCFT.Analysis.Rigidity.Newton.SectorFlow
public import UniqueCFT.Analysis.Rigidity.Newton.InterpolationBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single weighted Lipschitz bound handles points on the axis,
motion of the base parameter and collapse of the transverse radius.
The fixed-base specialization controls the short radial path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Sector

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] {B : Finset (Track E)}
    {a y y' z z' : E} {R K r d u w s t M : ℝ} (h : Regular B a R K) (i : Sector)

theorem drift_cost (hk : 1 ≤ K) : 1 ≤ 40*K^2 := by
  linarith only [one_le_pow₀ hk (n := 2)]

theorem drift_le (hy : ‖y‖ < R) (hy' : ‖y'‖ < R) (hr : r ∈ Icc (0:ℝ) R)
    (hu : u ∈ Icc (-1:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (hz : ‖z‖ < R) (hz' : ‖z'‖ < R)
    (hd : d ∈ Icc (0:ℝ) R) (hw : w ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h₁ : ‖y-z‖ ≤ M) (h₂ : |r-d| ≤ M) (h₃ : |r*u-d*w| ≤ M)
    (h₄ : ‖y'-z'‖ ≤ M) (h₅ : |s*r-t*d| ≤ M) :
    ‖drift h i s y y' r u - drift h i t z z' d w‖ ≤ 40*K^2*M := by
  have hM := (norm_nonneg _).trans h₁
  have hL := le_mul_of_one_le_left hM (drift_cost h.one)
  rcases (mul_nonneg hs.1 hr.1).eq_or_lt with he|hp
  · rw [drift_zero h i he.symm,zero_sub,norm_neg,drift_norm h i hz hz' hd hw ht]
    rw [← he,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg ht.1 hd.1)] at h₅
    exact h₅.trans hL
  rcases (mul_nonneg ht.1 hd.1).eq_or_lt with he|hq
  · rw [drift_zero h i he.symm,sub_zero,drift_norm h i hy hy' hr hu hs]
    rw [← he,sub_zero,abs_of_pos hp] at h₅
    exact h₅.trans hL
  obtain ⟨hx,hx',he⟩ := drift_args (a := a) hy hy' hr hs hp
  obtain ⟨hv,hv',hf⟩ := drift_args (a := a) hz hz' hd ht hq
  have hh := h.map_lip hx hx' he hv hv' hf hu hw
  simp only [dist_eq_norm,add_sub_add_left_eq_sub] at hh
  rw [drift,drift,point_dist]
  refine max_le (h₅.trans hL) (hh.trans ?_)
  have hk : 0 ≤ 8*K^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left
    (show ‖y-z‖ + |r-d| + |r*u-d*w| + ‖y'-z'‖ + |s*r-t*d| ≤ 5*M from
      by linarith only [h₁,h₂,h₃,h₄,h₅]) hk).trans_eq ?_
  ring

theorem radial_diff (hr : 0 ≤ r) (s t : ℝ) : |s*r-t*r| = r*|s-t| := by
  rw [← sub_mul,abs_mul,abs_of_nonneg hr,mul_comm]

theorem drift_speed_same (hy : ‖y‖ < R) (hr : r ∈ Icc (0:ℝ) R)
    (hu : u ∈ Icc (-1:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖drift h i s y y r u - drift h i t y y r u‖ ≤ 40*K^2*r*|s-t| := by
  have hn := mul_nonneg hr.1 (abs_nonneg (s-t))
  rw [mul_assoc (40*K^2)]
  apply drift_le h i hy hy hr hu hs hy hy hr hu ht
  · rwa [sub_self,norm_zero]
  · rwa [sub_self,abs_zero]
  · rwa [sub_self,abs_zero]
  · rwa [sub_self,norm_zero]
  exact (radial_diff hr.1 _ _).le

variable [NormedSpace ℝ E]

theorem scale_norm (ht : t ∈ Icc (0:ℝ) 1) (y : E) : ‖t • y‖ ≤ ‖y‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem scale_diff (s t : ℝ) (y : E) : ‖s • y - t • y‖ = ‖y‖*|s-t| := by
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]

theorem drift_speed (hy : ‖y‖ < R) (hr : r ∈ Icc (0:ℝ) R)
    (hu : u ∈ Icc (-1:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖drift h i s y (s • y) r u - drift h i t y (t • y) r u‖ ≤
      40*K^2*max ‖y‖ r*|s-t| := by
  have hn := mul_nonneg ((norm_nonneg _).trans (le_max_left ‖y‖ r)) (abs_nonneg (s-t))
  rw [mul_assoc (40*K^2)]
  apply drift_le h i hy ((scale_norm hs y).trans_lt hy) hr hu hs hy
    ((scale_norm ht y).trans_lt hy) hr hu ht
  · rwa [sub_self,norm_zero]
  · rwa [sub_self,abs_zero]
  · rwa [sub_self,abs_zero]
  · rw [scale_diff]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  rw [radial_diff hr.1]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

theorem drift_space (hy : ‖y‖ < R) (hr : r ∈ Icc (0:ℝ) R) (hu : u ∈ Icc (-1:ℝ) 1)
    (hz : ‖z‖ < R) (hd : d ∈ Icc (0:ℝ) R) (hw : w ∈ Icc (-1:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖drift h i t y (t • y) r u - drift h i t z (t • z) d w‖ ≤
      40*K^2*max ‖y-z‖ ‖i.point r u-i.point d w‖ := by
  rw [point_dist]
  have hf := (le_max_left |r-d| |r*u-d*w|).trans (le_max_right ‖y-z‖ _)
  apply drift_le h i hy ((scale_norm ht y).trans_lt hy) hr hu ht hz
    ((scale_norm ht z).trans_lt hz) hd hw ht (le_max_left _ _) hf
    ((le_max_right _ _).trans (le_max_right _ _))
  · rw [← smul_sub]
    exact (scale_norm ht _).trans (le_max_left _ _)
  rw [← mul_sub,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hf

end UniqueCFT.Rigidity.Newton.Sector
end
