module

public import StressTensor.Local.Remote.Profile
public import StressTensor.Local.Remote.Reading

/-! Strong convergence in the shared physical space, including every
positive limiting detector width. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter Metric MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ δ : ℝ} {R : ℕ → ℝ} {s : ℕ → ℕ}
    {x : ℕ → Site} {M L : ℕ} {y : Point 2} {f : RealTest}

variable (h : IsMagneticCFTLimit ν z μ W Δ)
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y)) (hML : M < L)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L})

include h hR hs hratio hδ hx hML hf

theorem tendsto_error :
    Tendsto (fun n => ∫ u, (Grid.spatial (s n) L
      (sensor ν z f (R n) (x n) (s n) L) u - profile δ Δ y f u)^2) atTop (𝓝 0) := by
  let S := closedBall (0 : Point 2) (L+1 : ℝ)
  have hS : IsCompact S := isCompact_closedBall _ _
  let C := SchwartzMap.seminorm ℝ 0 0 f
  have hC (u) : ‖f u‖ ≤ C := SchwartzMap.norm_le_seminorm ℝ f u
  let K := ‖factor δ Δ‖ + 1
  let g (n : ℕ) (u : Point 2) :=
    (Grid.spatial (s n) L (sensor ν z f (R n) (x n) (s n) L) u - profile δ Δ y f u)^2
  have hi : Integrable (S.indicator fun _ => (K*C+K*C)^2) volume :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  have hm (n : ℕ) : AEStronglyMeasurable (g n) volume :=
    (((Grid.spatial_measurable _ _ _).sub
      (profile_continuous δ Δ y f).measurable).pow_const _).aestronglyMeasurable
  have hb : ∀ᶠ n in atTop, ∀ᵐ u ∂volume, ‖g n u‖ ≤ S.indicator (fun _ => (K*C+K*C)^2) u := by
    filter_upwards [hs.eventually (eventually_gt_atTop 0),
      eventually_annulus hR hs hratio hδ hx hML hf,
      (tendsto_scale h hR hratio hδ).norm.eventually_le_const (lt_add_one _)] with n hsn hn hk
    refine Eventually.of_forall fun u => ?_
    unfold g
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu, norm_pow, spatial_sensor ν z hsn
        (fun _ hi => by_contra fun he => hi (hn _ he).2), profile]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) _
      · rw [norm_mul]
        exact mul_le_mul hk (hC _) (norm_nonneg _) (by unfold K; positivity)
      rw [norm_mul]
      exact mul_le_mul (le_of_lt (lt_add_one _)) (hC _) (norm_nonneg _) (by unfold K; positivity)
    have hv : (L:ℝ) + 1 < ‖u‖ := by
      simpa only [S,mem_closedBall,dist_zero_right,not_le] using hu
    have hz : (Grid.grid (s n)).site u ∉ Grid.Box (s n) L :=
      fun hmem => hv.not_ge (Grid.grid_support hsn hmem)
    rw [Grid.spatial, Grid.entry, dite_eq_right hz,
      profile_outside hδ hf (le_trans (le_of_lt (lt_add_one _)) hv.le),
      Set.indicator_of_notMem hu]
    norm_num
  have hl : ∀ᵐ u ∂volume, Tendsto (fun n => g n u) atTop (𝓝 0) :=
    Eventually.of_forall fun u => by
      simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using
        ((tendsto_spatial h hR hs hratio hδ hx hML hf u).sub_const (profile δ Δ y f u)).pow 2
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm) hb hi hl

theorem tendsto_sensor_explicit :
    Tendsto (fun n => Grid.siteLift (s n) L (sensor ν z f (R n) (x n) (s n) L))
      atTop (𝓝 ((profile_memLp (Δ := Δ) hδ hf).toLp _)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let v := (profile_memLp (Δ := Δ) hδ hf).toLp _
  have he (n : ℕ) : (∫ u, (Grid.spatial (s n) L
      (sensor ν z f (R n) (x n) (s n) L) u - profile δ Δ y f u)^2) =
      ‖Grid.siteLift (s n) L (sensor ν z f (R n) (x n) (s n) L) - v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (Grid.siteLift (s n) L (sensor ν z f (R n) (x n) (s n) L)) v,
      Grid.siteLift_spatial (s n) L (sensor ν z f (R n) (x n) (s n) L),
      (profile_memLp (Δ := Δ) hδ hf).coeFn_toLp] with u hu h₁ h₂
    rw [Real.inner_apply, hu, Pi.sub_apply, h₁, show v u = _ from h₂, sq]
  simpa only [he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (tendsto_error h hR hs hratio hδ hx hML hf).sqrt

theorem tendsto_sensor :
    ∃ v : Grid.Physical, Tendsto (fun n =>
      Grid.siteLift (s n) L (sensor ν z f (R n) (x n) (s n) L)) atTop (𝓝 v) :=
  ⟨_, tendsto_sensor_explicit h hR hs hratio hδ hx hML hf⟩

end StressTensor.Local.Remote
end
