module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import NonzeroQFT.SpectralYukawaMeasure

/-! Removal of positive spectral regularizers in a closed cone. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- Any sum of two support points survives convolution of positive measures. -/
theorem add_mem_support_conv {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [AddMonoid X] [ContinuousAdd X] [MeasurableAdd₂ X]
    {μ ν : Measure X} [SFinite ν] {x y : X} (hx : x ∈ μ.support) (hy : y ∈ ν.support) :
    x + y ∈ (μ.conv ν).support := by
  rw [(nhds_basis_opens (x+y)).mem_measureSupport]
  rintro U ⟨hxy, hU⟩
  rw [Measure.conv, Measure.map_apply measurable_add hU.measurableSet]
  obtain ⟨V, hV, W, hW, hVW⟩ :=
    mem_nhds_prod_iff.mp (continuous_add.continuousAt.preimage_mem_nhds (hU.mem_nhds hxy))
  refine lt_of_lt_of_le ?_ (measure_mono hVW)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((Measure.mem_support_iff_forall x).mp hx V hV).ne'
    ((Measure.mem_support_iff_forall y).mp hy W hW).ne'

/-- If the regularizers have support points approaching zero, every closed support
bound on the convolved measures passes back to the original measure. -/
theorem support_subset_of_conv_of_tendsto_zero {X ι : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [AddMonoid X] [ContinuousAdd X] [MeasurableAdd₂ X] {l : Filter ι} [l.NeBot]
    (μ : Measure X) (ν : ι → Measure X) [∀ i, SFinite (ν i)]
    (s : ι → X) (hs : Tendsto s l (𝓝 0)) (hsupp : ∀ᶠ i in l, s i ∈ (ν i).support)
    {C : Set X} (hc : IsClosed C) (hconv : ∀ᶠ i in l, (μ.conv (ν i)).support ⊆ C) :
    μ.support ⊆ C := by
  intro x hx
  apply hc.mem_of_tendsto (show Tendsto (fun i => x + s i) l (𝓝 x) by
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hs)
  filter_upwards [hsupp, hconv] with i hi hC
  exact hC (add_mem_support_conv hx hi)

/-- Weighting the spectral measure by a strictly positive forward heat multiplier
does not change its support. -/
theorem support_withDensity_of_ae_ne_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) {w : X → ℝ≥0∞} (hw : Measurable w)
    (hpos : ∀ᵐ x ∂μ, w x ≠ 0) : (μ.withDensity w).support = μ.support :=
  Subset.antisymm (withDensity_absolutelyContinuous μ w).support_mono
    (withDensity_absolutelyContinuous' hw.aemeasurable hpos).support_mono

/-- The two coordinate spectral inequalities in (A16). -/
def coordinateSpectralCone : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, |x.2 i| ≤ x.1}

theorem isClosed_coordinateSpectralCone : IsClosed coordinateSpectralCone := by
  simp only [coordinateSpectralCone, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le
    (((PiLp.continuous_apply 2 _ i).comp continuous_snd).abs) continuous_fst

/-- Applying (A15) at arbitrarily small masses recovers the coordinate cone for
the unregularized spectral measure (A16). At every positive mass the shell
contains its rest point (m, 0) in its support. -/
theorem support_coordinateCone_of_yukawa (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) (A : ℝ)
    (hreg : ∀ m : ℝ, 0 < m → coordinateSpectralCone ∈ ae (μ.conv (yukawaShellMeasure m A))) :
    μ.support ⊆ coordinateSpectralCone := by
  have instS (m : ℝ) : SFinite (yukawaShellMeasure m A) := by
    unfold yukawaShellMeasure
    infer_instance
  let s : ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun m => (m,0)
  have hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0) :=
    (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin 2))))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  apply support_subset_of_conv_of_tendsto_zero μ (fun m => yukawaShellMeasure m A) s hs
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)] with m hm
    exact yukawaShellMeasure_rest_mem_support hm A
  · exact isClosed_coordinateSpectralCone
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)] with m hm
    exact Measure.support_subset_of_isClosed isClosed_coordinateSpectralCone (hreg m hm)

end NonzeroQFT
end
