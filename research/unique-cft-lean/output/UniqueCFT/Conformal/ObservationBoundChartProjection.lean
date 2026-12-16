module

public import UniqueCFT.Conformal.ObservationBoundSignalChartDose

/-! Projection of the original profiles onto a chart window is exactly
the deterministic window mask in the global finite Gaussian space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling
open scoped RealInnerProductSpace

theorem StableMask.select_restricted {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} {D : Set X} {V : Submodule ℝ (Lp ℝ 2 ρ)}
    (h : StableMask V D) {u : Lp ℝ 2 (ρ.restrict D)} {v : V}
    (he : ⇑u =ᵐ[ρ.restrict D] ⇑v.val) :
    extendSignal ρ h.measurable u = (h.select v 0).val := by
  rw [h.select_coe, switchInput_projection h.measurable, Submodule.coe_zero,
    map_zero, sub_zero, add_zero]
  apply Lp.ext
  exact (extendSignal_ae h.measurable u).trans
    (((ae_eq_restrict_iff_indicator_ae_eq h.measurable).mp he).trans
      (maskProjection_apply h.measurable v.val).symm)

namespace Spin.AlignedGrid.ChartBounds

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (hg : G.ChartBounds) {J : Type} [Finite J]
    (F : SpatialFamily (volume : Measure (Point 2)) J)

theorem restrictedSite_orthogonal (n : ℕ) (c : G.CellIndex) (j : Fin 3) :
    Signal.Orthogonal (hg.restrictedSite n c j) :=
  (hg.restricted_fibers n c j).orthogonal

theorem localInclusion_restrictedSite (n : ℕ) (c : G.CellIndex) (j : Fin 3) (z : ↥(G.sites n)) :
    hg.localInclusion F n c (hg.restrictedSite n c j z) =
      (hg.joint_window F n c).select ((hg.jointReport F).site n j z) 0 := by
  apply Subtype.ext
  rw [hg.localInclusion_coe]
  exact (hg.joint_window F n c).select_restricted
    ((hg.restrictedSite_ae n c j z).trans
      (ae_restrict_of_ae ((hg.jointReport F).signalVectors n j z).symm))

theorem inner_localReadout (n : ℕ) (c : G.CellIndex) (j : Fin 3) (z : ↥(G.sites n))
    (y : ((hg.jointReport F).family n).span) :
    ⟪hg.restrictedSite n c j z, hg.localReadout F n c y⟫ =
      ⟪(hg.jointReport F).site n j z, (hg.joint_window F n c).select y 0⟫ := by
  rw [localReadout, readProjection_inner_right, hg.localInclusion_restrictedSite,
    (hg.joint_window F n c).inner_parts, inner_zero_right, add_zero]

end Spin.AlignedGrid.ChartBounds
end UniqueCFT.Observation
end
