module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same-side circle transformation acts by a positive dilation
in the half-angle coordinate. The resulting angular speed is bounded
above and below throughout the part of the old arc used in the test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Set Real

def angleScale (r : ℝ) := 1 + 2*r/3

def theta (r t : ℝ) := 2 * arctan (angleScale r * tan (t/2))

def thetaSpeed (r t : ℝ) :=
  angleScale r / (cos (t/2)^2 + angleScale r^2 * sin (t/2)^2)

def sweep (r β φ : ℝ) := theta r (3*β) - theta r (3*β-φ)

variable {r t u β φ : ℝ}

theorem half_cos (ht : t ∈ Icc (0:ℝ) 1) : 0 < cos (t/2) :=
  cos_pos_of_mem_Ioo ⟨by linarith only [ht.1,pi_gt_three],by linarith only [ht.2,pi_gt_three]⟩

theorem angleScale_bounds (hr : r ∈ Icc (2:ℝ) 4) : angleScale r ∈ Icc (7/3:ℝ) (11/3) :=
  ⟨by unfold angleScale; linarith only [hr.1],by unfold angleScale; linarith only [hr.2]⟩

theorem theta_smooth (r : ℝ) : ContDiffOn ℝ 1 (theta r) (Icc 0 1) := by
  intro t ht
  have hu : ContDiffAt ℝ 1 (fun z : ℝ => z/2) t := contDiffAt_id.div_const _
  have hv : ContDiffAt ℝ 1 (tan ∘ fun z : ℝ => z/2) t :=
    (contDiffAt_tan.mpr (half_cos ht).ne').comp t hu
  exact (contDiffAt_const.mul ((contDiffAt_const.mul hv).arctan)).contDiffWithinAt

theorem theta_deriv (r : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (theta r) (thetaSpeed r t) t := by
  have hc := half_cos ht
  have hu := (hasDerivAt_tan hc.ne').comp t ((hasDerivAt_id' t).div_const 2)
  have hd := (((hu.const_mul (angleScale r)).arctan).const_mul 2)
  convert hd using 1 <;> try rfl
  rw [thetaSpeed,Function.comp_apply,tan_eq_sin_div_cos]
  field_simp

theorem thetaSpeed_bounds (hr : r ∈ Icc (2:ℝ) 4) (ht : t ∈ Icc (0:ℝ) 1) :
    thetaSpeed r t ∈ Icc (1/2:ℝ) 8 := by
  obtain ⟨h₁,h₂⟩ := angleScale_bounds hr
  have hp : 0 < angleScale r := by linarith only [h₁]
  have hc := half_cos ht
  have hv : 0 < cos (t/2)^2 + angleScale r^2*sin (t/2)^2 := by positivity
  have hi : sin (t/2)^2 ≤ (1/2:ℝ)^2 :=
    sin_sq_le_sq.trans (pow_le_pow_left₀ (by linarith only [ht.1])
      (by linarith only [ht.2]) _)
  have hu := mul_le_mul (pow_le_pow_left₀ hp.le h₂ 2) hi (sq_nonneg _) (sq_nonneg _)
  have hl := sin_sq_add_cos_sq (t/2)
  rw [thetaSpeed,mem_Icc,le_div_iff₀ hv,div_le_iff₀ hv]
  constructor
  · linarith only [hu,h₁,hl,sq_nonneg (sin (t/2))]
  linarith only [h₂,hi,hl,mul_nonneg (sq_nonneg (angleScale r)) (sq_nonneg (sin (t/2)))]

theorem theta_strict (hr : r ∈ Icc (2:ℝ) 4) :
    StrictMonoOn (theta r) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (theta_smooth r).continuousOn
  intro t ht
  have hh := interior_subset ht
  rw [(theta_deriv r hh).deriv]
  exact (by norm_num : (0:ℝ)<1/2).trans_le (thetaSpeed_bounds hr hh).1

theorem theta_change (hr : r ∈ Icc (2:ℝ) 4) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (htu : t ≤ u) :
    theta r u - theta r t ∈ Icc ((1/2)*(u-t)) (8*(u-t)) := by
  have h := (theta_smooth r).continuousOn
  have hd : DifferentiableOn ℝ (theta r) (interior (Icc 0 1)) :=
    fun _ hx => (theta_deriv r (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hh (x) (hx : x ∈ interior (Icc (0:ℝ) 1)) :
      deriv (theta r) x ∈ Icc (1/2:ℝ) 8 := by
    rw [(theta_deriv r (interior_subset hx)).deriv]
    exact thetaSpeed_bounds hr (interior_subset hx)
  exact ⟨(convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv h hd (fun x hx => (hh x hx).1)
    _ ht _ hu htu,(convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le h hd
      (fun x hx => (hh x hx).2) _ ht _ hu htu⟩

theorem theta_zero (r : ℝ) : theta r 0 = 0 := by simp [theta]

end UniqueCFT.Geometry.RepairArc
end
