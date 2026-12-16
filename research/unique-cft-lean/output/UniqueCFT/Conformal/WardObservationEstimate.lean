module

public import UniqueCFT.Conformal.WardObservationJoint
public import UniqueCFT.Conformal.ObservationBoundDensityShift
public import UniqueCFT.Conformal.ObservationBoundGridEstimates

/-! Assembly in a single finite-dimensional Gaussian report. Deformation
and screening estimates are the remaining analytic inputs. The linear
test and its truncations use the original critical spin law throughout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {I : Type} [Finite I] {F : SpatialFamily (volume : Measure (Point 2)) I}
    {A B C J b c₀ : ℝ} {K : CorrelationKernel}

/-- No assumption about cell mixing, noise independence, annulus moments
or reflection parity is present. All are derived from the explicit
sampler, masks and local chart readouts. -/
def estimates (hg : G.ChartBounds) {D : (hg.jointReport F).Logs}
    (ht : (hg.jointReport F).ContainsTruncations)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ < 3 / 2) (hβ : s.β = 3 - Δ) (hδ : s.δ ≤ 1)
    (hL : 1 < s.L) (hc : 2 * (s.h * s.L) ≤ c₀) (hC : 0 ≤ C)
    (hA : C * (2 : ℝ) ^ (1 - s.δ) ≤ A) (hB : C ≤ B)
    (hB' : 4 * C * (3 : ℝ) ^ (1 - s.δ) ≤ B) (hJ : 2 * J ≤ B)
    (hd : (hg.jointReport F).ExactMaskModel D)
    (hlocal : ∀ᶠ n in atTop, ∀ c : G.CellIndex, c.val ∉ frozen G.N G.M G.K →
      (hg.jointReport F).ReadsLocal D hg n c (hg.localInclusion F n c))
    (hdef : MaskedLog.Deformation s atTop (hg.jointReport F).sampleMeasure D C c₀)
    (hp : MaskedLog.Screening s atTop (hg.jointReport F).sampleMeasure D (timeParameter s.h) J)
    (hn : MaskedLog.Screening s atTop (hg.jointReport F).sampleMeasure D (-timeParameter s.h) J)
    (hplus : (hg.jointReport F).ShiftBound 1 B)
    (hminus : (hg.jointReport F).ShiftBound 2 B) :
    (hg.jointReport F).Estimates B A (ballCost K Δ ‖f.toBoundedContinuousFunction‖) b where
  logs := D
  outside := (hg.jointReport F).outsideReadout ht
  model := hd.maskModel.fullModel
  plus := hd.maskModel.fullModel.logControl_of_shift hdef hc hB (by decide) hplus
  minus := hd.maskModel.fullModel.logControl_of_shift hdef hc hB (by decide) hminus
  replacement := hdef.replacement G.mesh G.radius hg.small hc hδ hC hB'
    (timeParameter_sq _) hJ hp hn
  moment := (hg.jointReport F).limGridMoment ht hf hs hK hlo hhi hβ hdef hg.small hc hC hA
  locality := hlocal.mono fun _ hn' => joint_locality ht hf hL hd hn' (2 * b)

end UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds
end
