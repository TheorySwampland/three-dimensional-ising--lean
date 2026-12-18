module

public import StressTensor.Local.Fourier.Basic
public import StressTensor.Local.Grid.Lift

/-! The sampled vector converges in the common physical Hilbert space.
The equality on the whole floor cell includes cells outside the box. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Fourier

open Filter MeasureTheory Metric QFTInfra.Foundation QFTModel.Ising3D Grid
open scoped Topology RealInnerProductSpace

variable {s M : ℕ} {φ : RealTest}

theorem spatial_sample (hs : 0 < s)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) (x : Point 2) :
    spatial s M (sample s M φ) x = φ (latticePoint (s:ℝ)⁻¹ ((grid s).site x)) := by
  simp only [spatial, entry, width_eq s hs]
  split
  · rw [sample_apply, mul_inv_cancel_left₀ (by positivity)]
  · next h => exact (outside hs hφ _ h).symm

theorem near (hs : 0 < s) (x : Point 2) :
    ‖latticePoint (s:ℝ)⁻¹ ((grid s).site x) - x‖ ≤ (s:ℝ)⁻¹ := by
  simpa only [width_eq s hs] using (grid s).close x

theorem spatial_limit (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)})
    (x : Point 2) :
    Tendsto (fun s => spatial s M (sample s M φ) x) atTop (𝓝 (φ x)) := by
  have h : Tendsto (fun s : ℕ => latticePoint (s:ℝ)⁻¹ ((grid s).site x)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_gt_atTop 0).mono fun _ hs => near hs x) (mesh.mono_right nhdsWithin_le_nhds)
  exact ((φ.continuous.tendsto _).comp h).congr'
    ((eventually_gt_atTop 0).mono fun _ hs => (spatial_sample hs hφ x).symm)

theorem error_limit (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) :
    Tendsto (fun s => ∫ x, (spatial s M (sample s M φ) x - φ x)^2) atTop (𝓝 0) := by
  let S : Set (Point 2) := closedBall 0 (M+1 : ℝ)
  have hS : IsCompact S := isCompact_closedBall _ _
  let C := SchwartzMap.seminorm ℝ 0 0 φ
  have hC (x) : ‖φ x‖ ≤ C := SchwartzMap.norm_le_seminorm ℝ φ x
  let f := fun s x => (spatial s M (sample s M φ) x - φ x)^2
  have hi : Integrable (S.indicator fun _ => (C+C)^2) volume :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  have hm (s : ℕ) : AEStronglyMeasurable (f s) volume :=
    (((spatial_measurable s M _).sub φ.continuous.measurable).pow_const _).aestronglyMeasurable
  have hb : ∀ᶠ s in atTop, ∀ᵐ x ∂volume, ‖f s x‖ ≤ S.indicator (fun _ => (C+C)^2) x := by
    filter_upwards [eventually_gt_atTop 0] with s hs
    refine Eventually.of_forall fun x => ?_
    unfold f
    rw [spatial_sample hs hφ, norm_pow]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _))) 2
    have hzero (y : Point 2) (hy : ‖y-x‖ ≤ 1) : φ y = 0 := by
      by_contra he
      apply hx
      rw [mem_closedBall,dist_zero_right]
      have hz : ‖y‖ < (M:ℝ) := hφ (subset_tsupport _ he)
      rw [← sub_sub_cancel y x]
      exact (norm_sub_le _ _).trans (add_le_add hz.le hy)
    rw [hzero _ ((near hs x).trans (inv_le_one_of_one_le₀ (by exact_mod_cast hs))),
      hzero x (by simp), sub_zero, norm_zero, Set.indicator_of_notMem hx]
    norm_num
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun s => f s x) atTop (𝓝 0) :=
    Eventually.of_forall fun x => by
      simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using
        (((spatial_limit hφ x).sub_const (φ x)).pow 2)
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm) hb hi hlim)

theorem lift_tendsto (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) :
    Tendsto (fun s => siteLift s M (sample s M φ)) atTop (𝓝 (φ.toLp 2 volume)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (s : ℕ) : (∫ x, (spatial s M (sample s M φ) x - φ x)^2) =
      ‖siteLift s M (sample s M φ) - φ.toLp 2 volume‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (siteLift s M (sample s M φ)) (φ.toLp 2 volume),
      siteLift_spatial s M (sample s M φ), φ.coeFn_toLp 2 volume] with x h h₁ h₂
    rw [Real.inner_apply, h, Pi.sub_apply, h₁, h₂, sq]
  simpa only [he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using (error_limit hφ).sqrt

end StressTensor.Local.Fourier
end
