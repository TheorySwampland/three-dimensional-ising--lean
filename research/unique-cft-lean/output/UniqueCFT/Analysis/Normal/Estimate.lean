module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform second-order control of bounded holomorphic maps on a
Banach ball. Subtract the first derivative before applying Schwarz's
lemma a second time. No local compactness of the source is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Set Filter Metric Asymptotics
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : E} {r M : ℝ} {f : E → F}

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
theorem image_ball (hr : 0 < r) (hb : ∀ z ∈ ball x r, ‖f z‖ ≤ M) :
    MapsTo f (ball x r) (closedBall (f x) (2*M)) := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb z hz) (hb x (mem_ball_self hr)))

theorem derivative_bound (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ z ∈ ball x r, ‖f z‖ ≤ M) : ‖fderiv ℂ f x‖ ≤ 2*M/r :=
  Complex.norm_fderiv_le_div_of_mapsTo_ball hd (image_ball hr hb) hr

theorem quadratic (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ z ∈ ball x r, ‖f z‖ ≤ M) {z : E} (hz : z ∈ ball x r) :
    ‖f z - f x - fderiv ℂ f x (z-x)‖ ≤ (4*M/r^2)*‖z-x‖^2 := by
  let A := fderiv ℂ f x
  let g (y) := f y - A y
  have hg : DifferentiableOn ℂ g (ball x r) := hd.sub A.differentiable.differentiableOn
  have he (y) : g y - g x = f y - f x - A (y-x) := by
    rw [map_sub]
    exact sub_sub_sub_comm _ _ _ _
  have hm : MapsTo g (ball x r) (closedBall (g x) (4*M)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm,he]
    have hf := mem_closedBall.mp (image_ball hr hb hy)
    rw [dist_eq_norm] at hf
    have ha := (A.le_opNorm (y-x)).trans
      (mul_le_mul (derivative_bound hr hd hb) (mem_ball_iff_norm.mp hy).le
        (norm_nonneg _) ((norm_nonneg _).trans (derivative_bound hr hd hb)))
    rw [div_mul_cancel₀ _ hr.ne'] at ha
    exact (norm_sub_le _ _).trans (by linarith only [hf,ha])
  have hi : (fun y => g y - g x) =o[𝓝 x] (fun y => ‖y-x‖^1) := by
    simp_rw [he,pow_one]
    exact (hd.differentiableAt (ball_mem_nhds _ hr)).hasFDerivAt.isLittleO.norm_right
  have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hg hm hi hz
  rw [dist_eq_norm,he,dist_eq_norm] at h
  exact h.trans_eq (by rw [div_pow]; ring)

end UniqueCFT.NormalFamily
end
