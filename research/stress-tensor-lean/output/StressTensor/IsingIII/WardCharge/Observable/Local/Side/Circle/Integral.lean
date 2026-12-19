module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A bounded pointwise limit on the circle determines a holomorphic
limit in the disk by dominated convergence in Cauchy's formula. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Side.Circle

open Set Metric Filter MeasureTheory Complex
open scoped Topology

variable {R B : ℝ} {u : ℕ → ℂ → ℂ} {f : ℂ → ℂ}

theorem limit_of_boundary (hR : 0 < R)
    (hu : ∀ n, DifferentiableOn ℂ (u n) (closedBall 0 R))
    (hb : ∀ n z, ‖z‖ = R → ‖u n z‖ ≤ B)
    (ht : ∀ z, ‖z‖ = R → Tendsto (fun n => u n z) atTop (𝓝 (f z))) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧
      ∀ z : ℂ, ‖z‖ < R → Tendsto (fun n => u n z) atTop (𝓝 (g z)) := by
  have hm (θ : ℝ) : ‖circleMap 0 R θ‖ = R :=
    (norm_circleMap_zero R θ).trans (abs_of_pos hR)
  have hc (n : ℕ) : Continuous (fun θ => u n (circleMap 0 R θ)) :=
    (hu n).continuousOn.comp_continuous (continuous_circleMap 0 R)
      (fun θ => sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le θ))
  have hi : CircleIntegrable f 0 R := by
    rw [circleIntegrable_def]
    refine IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const ?_ ?_
    · exact aestronglyMeasurable_of_tendsto_ae (f := fun n θ => u n (circleMap 0 R θ)) atTop
        (fun n => (hc n).aestronglyMeasurable) (ae_of_all _ fun θ => ht _ (hm θ))
    · exact ae_of_all _ fun θ => le_of_tendsto (ht _ (hm θ)).norm
        (Eventually.of_forall fun n => hb n _ (hm θ))
  let F (g : ℂ → ℂ) (z : ℂ) := ∮ w in C(0, R), (w - z)⁻¹ • g w
  refine ⟨fun z => (2 * Real.pi * I : ℂ)⁻¹ • F f z, ?_, ?_⟩
  · have hd : DifferentiableOn ℂ (F f) (ball 0 R) := by
      intro z hz
      have hn : z ∉ sphere (0 : ℂ) |R| := by
        rw [abs_of_pos hR, mem_sphere]
        exact (mem_ball.mp hz).ne
      exact (hasDerivAt_circleIntegral_sub_inv_smul hi hn).differentiableAt.differentiableWithinAt
    exact hd.const_smul (2 * Real.pi * I : ℂ)⁻¹
  intro z hz
  have hgap (θ : ℝ) : R - ‖z‖ ≤ ‖circleMap 0 R θ - z‖ := by
    simpa only [hm] using norm_sub_norm_le (circleMap 0 R θ) z
  have hsep (θ : ℝ) : circleMap 0 R θ - z ≠ 0 :=
    norm_pos_iff.mp ((sub_pos.mpr hz).trans_le (hgap θ))
  have hd : Continuous (deriv (circleMap 0 R)) := by
    rw [funext (deriv_circleMap _ _)]
    exact (continuous_circleMap _ _).mul continuous_const
  have hi' : Continuous (fun θ => (circleMap 0 R θ - z)⁻¹) :=
    ((continuous_circleMap 0 R).sub continuous_const).inv₀ hsep
  have hF : Tendsto (fun n => F (u n) z) atTop (𝓝 (F f z)) := by
    simp only [F, circleIntegral_def_Icc]
    refine tendsto_integral_of_dominated_convergence (fun _ => R * ((R - ‖z‖)⁻¹ * B)) ?_ ?_ ?_ ?_
    · exact fun n => (hd.smul (hi'.smul (hc n))).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      refine ae_of_all _ fun θ => ?_
      rw [norm_smul, norm_smul, deriv_circleMap, norm_mul, hm, norm_I, mul_one, norm_inv]
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (inv_anti₀ (sub_pos.mpr hz) (hgap θ)) (hb n _ (hm θ)) (norm_nonneg _)
        (inv_nonneg.mpr (sub_nonneg.mpr hz.le))) hR.le
    · exact ae_of_all _ fun θ =>
        ((ht _ (hm θ)).const_smul (circleMap 0 R θ - z)⁻¹).const_smul (deriv (circleMap 0 R) θ)
  refine (hF.const_smul (2 * Real.pi * I : ℂ)⁻¹).congr (fun n => ?_)
  have hcl := ((hu n).mono closure_ball_subset_closedBall).diffContOnCl
  exact hcl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (show z ∈ ball (0 : ℂ) R by simpa only [mem_ball, dist_zero_right] using hz)

end StressTensor.IsingIII.WardCharge.Observable.Local.Side.Circle
end
