module

public import StressTensor.IsingIII.Generation.Anchor.Borel
public import StressTensor.IsingIII.Generation.Multiplier.Main

/-! Preservation of the three multiplication graphs suffices for
commutation with independently truncated separated plane products. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Anchor

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic UniqueCFT.Entropy.Planar
open scoped InnerProductSpace Topology ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {P : GNS.space R →L[ℂ] GNS.space R}

theorem of_graph (hp : IsSelfAdjoint P)
    (hg : ∀ u v, EvenPair.Separated u v →
      Multiplier.Graph ((M.identification hμ).conjStarAlgEquiv P)
        (fun ω => Plane.Profile.standard.limit hμ u ω * Plane.Profile.standard.limit hμ v ω)) :
    PlanePair.CommutesSeparated M hμ P := by
  apply of_borel M hμ
  intro u v w huv huw hvw F hF _ f hf he
  let V := (M.identification hμ).conjStarAlgEquiv
  have hp' : IsSelfAdjoint (V P) :=
    (V.map_star' P).symm.trans (congrArg V hp.star_eq)
  have hq (t : Plane.trials) :
      AEStronglyMeasurable[Coupling.globalGerm] (Plane.Profile.standard.limit hμ t)
        (Probe.law μ p).toMeasure :=
    lpMeas.aestronglyMeasurable ((Wick.traceProfile hμ).onTrials t)
  exact Multiplier.triple hp' ((hq u).mul (hq v)) ((hq u).mul (hq w)) ((hq v).mul (hq w))
    (hg u v huv) (hg u w huw) (hg v w hvw) hF hf he

end StressTensor.IsingIII.Generation.Anchor
end
