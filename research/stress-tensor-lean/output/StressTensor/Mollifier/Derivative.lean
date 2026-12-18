module

public import StressTensor.Mollifier.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Put every derivative on the fixed test, then use the uniform
continuity of its compactly supported derivatives. Swapping the
two scalar factors gives the formula for a translated window. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mollifier

open Filter MeasureTheory QFTInfra.Foundation Metric ContinuousLinearMap
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology ContDiff Convolution Pointwise

variable {φ : RealTest} {δ ε : ℝ} {f : Point 2 → ℝ} {H : Point 2 → Tensor}

theorem smooth_iterated (φ : RealTest) (hc : HasCompactSupport f)
    (hd : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedFDeriv ℝ n (smooth φ f) =
      (φ : Point 2 → ℝ) ⋆[lsmul ℝ ℝ, volume] iteratedFDeriv ℝ n f := by
  induction n with
  | zero =>
    funext x
    let T := (continuousMultilinearCurryFin0 ℝ (Point 2) ℝ).symm.toLinearIsometry
    change T (∫ y, φ y • f (x-y)) = ∫ y, φ y • T (f (x-y))
    rw [← T.integral_comp_comm]
    simp only [map_smul]
  | succ n ih =>
    funext x
    have hd' : ContDiff ℝ 1 (iteratedFDeriv ℝ n f) :=
      hd.iteratedFDeriv_right (by simp)
    have hc' := hc.iteratedFDeriv (𝕜 := ℝ) n
    have hp := (hc'.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
      (φ.continuous.locallyIntegrable (μ := volume)) hd' x).fderiv
    let T : (Point 2 →L[ℝ] Point 2 [×n]→L[ℝ] ℝ) →ₗᵢ[ℝ] Point 2 [×(n+1)]→L[ℝ] ℝ :=
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n + 1) => Point 2) ℝ).symm.toLinearIsometry
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, hp]
    change T (∫ y, φ y • fderiv ℝ (iteratedFDeriv ℝ n f) (x-y)) =
      ∫ y, φ y • T (fderiv ℝ (iteratedFDeriv ℝ n f) (x-y))
    rw [← LinearIsometry.integral_comp_comm (𝕜 := ℝ)
      (E := Point 2 →L[ℝ] Point 2 [×n]→L[ℝ] ℝ) (F := Point 2 [×(n+1)]→L[ℝ] ℝ) T]
    simp only [map_smul]

theorem smooth_estimate (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f)
    (n : ℕ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ φ : RealTest, IsUnitBumpAt φ 0 δ → ∀ x : Point 2,
      ‖iteratedFDeriv ℝ n (smooth φ f) x - iteratedFDeriv ℝ n f x‖ ≤ ε := by
  have hcont : Continuous (iteratedFDeriv ℝ n f) :=
    hd.continuous_iteratedFDeriv (by simp)
  have hu := (hc.iteratedFDeriv (𝕜 := ℝ) n).uniformContinuous_of_continuous hcont
  obtain ⟨δ,hδ,hb⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ/2,half_pos hδ,fun φ hφ x => ?_⟩
  rw [smooth_iterated φ hc hd,← dist_eq_norm]
  exact dist_convolution_le hε.le
    (hφ.support.trans (closedBall_subset_ball (half_lt_self hδ))) hφ.nonneg hφ.mass
    hcont.aestronglyMeasurable (fun _ hy => (hb (mem_ball.mp hy)).le)

theorem smear_estimate (hH : IsTensorTest H) (N : ℕ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ φ : RealTest, IsUnitBumpAt φ 0 δ →
      ∀ (i j : Fin 3) (n : ℕ), n ≤ N → ∀ x : Point 2,
        ‖iteratedFDeriv ℝ n (fun y => smear φ H y i j) x -
          iteratedFDeriv ℝ n (fun y => H y i j) x‖ ≤ ε := by
  have h (i j : Fin 3) (n : Fin (N+1)) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ φ : RealTest, IsUnitBumpAt φ 0 δ → ∀ x : Point 2,
        ‖iteratedFDeriv ℝ n.val (fun y => smear φ H y i j) x -
          iteratedFDeriv ℝ n.val (fun y => H y i j) x‖ ≤ ε := by
    obtain ⟨s,hs,h'⟩ := smooth_estimate (entry_compact hH.1 i j) (hH.2.2 i j) n.val hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with δ hδ φ hφ
    exact h' φ (hφ.mono (le_of_lt hδ))
  have ht := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr (h i j)
  obtain ⟨δ,hδ,h'⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and ht).exists
  exact ⟨δ,hδ,fun φ hφ i j n hn => h' i j ⟨n,by omega⟩ φ hφ⟩

end StressTensor.Mollifier
end
