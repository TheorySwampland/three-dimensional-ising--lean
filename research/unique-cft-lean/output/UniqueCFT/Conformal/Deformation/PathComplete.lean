module

public import UniqueCFT.Conformal.Deformation.PathFull
public import UniqueCFT.Conformal.Deformation.PathChart

/-! The actual aligned report satisfies the three families of single
patch estimates. The refinement and the cost are chosen before the
microscopic grid, independently of the mask and the cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Deformation

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (hg : G.ChartBounds) {J : Type} [Finite J]
    (F : SpatialFamily (volume : Measure (Point 2)) J) {K : CorrelationKernel}

/-- No hypothesis on conditional likelihoods, tensor moments or
intermediate signal spaces remains in this bound. -/
theorem stepBounds (q : PathParameter ν K s.δ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 1 / 2 ≤ Δ) (hhi : Δ ≤ 1) (hδ : 0 < s.δ) (hδ' : s.δ < 1)
    (hl : s.N * s.L * s.h < refinementThreshold q.k)
    (hm : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold q.k) :
    hg.StepBounds F q.k q.cost q.eight hl hm :=
  ⟨(hg.jointReport F).fullStep q hs hK hlo hhi hδ hδ' hl,
    fun c _ => hg.chartStep q hs hK hlo hhi hδ hδ' hm c,
    (hg.jointReport F).shiftStep q hs hK hlo hhi hδ hδ' hl⟩

end UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds
end
