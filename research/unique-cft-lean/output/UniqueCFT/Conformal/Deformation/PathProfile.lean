module

public import UniqueCFT.Conformal.Deformation.StageGrid
public import UniqueCFT.Conformal.Deformation.PathSpace
public import UniqueCFT.Conformal.ObservationBoundCellProfile

/-! Spatial realization of every intermediate stage. The stage profile
is supported on the original dose set. It is square integrable even
though the lattice sampler and the dose may be discontinuous. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Sampling Tiling Deformation

variable {ν : CriticalState} {p : NormalizationTest} {M Δ R : ℝ}
    {P : Grid M⁻¹} {dose φ ψ : Point 2 → ℝ} {z b c : Point 2}

theorem patchProfile_measurable (hd : Measurable dose) (hφ : Measurable φ) (i : Site) :
    Measurable (patchProfile ν p Δ P dose z b c φ i) := by
  have hs : MeasurableSet {x | P.site (patchMap z b c φ x) = i} :=
    (P.measurable.comp (patchMap_measurable z b c hφ)) (measurableSet_singleton _)
  exact (measurable_const.mul (hd.mul (patchWeight_measurable Δ z b c hφ))).mul
    (Measurable.ite hs measurable_const measurable_const)

theorem patchProfile_memLp {ρ : Measure (Point 2)} (hρ : ρ ≤ volume)
    {D : Set (Point 2)} (hd : CompactDose D dose) (hφ : Measurable φ)
    (h : RegularStage R z b c φ) (hs : ∀ᵐ x ∂ρ, dose x ≠ 0 → ‖x - z‖ ≤ R)
    (i : Site) : MemLp (patchProfile ν p Δ P dose z b c φ i) 2 ρ := by
  let A := Metric.closedBall z R
  let f := patchProfile ν p Δ P dose z b c φ i
  have hf : Measurable f := patchProfile_measurable hd.measurable hφ _
  have he : A.indicator f =ᵐ[ρ] f := by
    filter_upwards [hs] with x hx
    by_cases hm : x ∈ A
    · exact Set.indicator_of_mem hm _
    have hz : dose x = 0 := by
      by_contra hn
      exact hm (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx hn))
    simp [Set.indicator_of_notMem hm, f, patchProfile, hz]
  have hc : ContinuousOn (patchWeight Δ z b c φ) A := by
    intro x hx
    exact ((h x (by simpa [A, Metric.mem_closedBall, dist_eq_norm] using hx)).magnetic Δ
      ).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall z R).exists_bound_of_continuousOn hc
  obtain ⟨C, hC⟩ := hd.bounded
  have hA : MeasurableSet A := measurableSet_closedBall
  have : IsFiniteMeasure (ρ.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (hρ A).trans_lt (isCompact_closedBall z R).measure_lt_top⟩
  rw [← memLp_congr_ae he, memLp_indicator_iff_restrict hA.nullMeasurableSet]
  apply MemLp.of_bound hf.aestronglyMeasurable (‖(normalization ν p M⁻¹)⁻¹‖ * (C * B))
  filter_upwards [ae_restrict_mem hA] with x hx
  have hmul : ‖dose x * patchWeight Δ z b c φ x‖ ≤ C * B := by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hC x) (hB x hx) (norm_nonneg _) ((abs_nonneg _).trans (hC x))
  unfold f patchProfile
  split
  · rw [mul_one, norm_mul]
    exact mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
  · rw [mul_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hmul)

theorem patchProfile_same {x : Point 2} (h : φ x = ψ x) (i : Site) :
    patchProfile ν p Δ P dose z b c φ i x = patchProfile ν p Δ P dose z b c ψ i x := by
  simp only [patchProfile, patchMap, patchWeight, h]
  congr 1

theorem patchProfile_last {x : Point 2} (h : dose x ≠ 0 → φ x = 1) (i : Site) :
    patchProfile ν p Δ P dose z b c φ i x = patchProfile ν p Δ P dose z c b 0 i x := by
  by_cases hx : dose x = 0
  · simp [patchProfile, hx]
  · simp [patchProfile, patchMap, patchWeight, h hx]

end UniqueCFT.Observation.Spin
end
