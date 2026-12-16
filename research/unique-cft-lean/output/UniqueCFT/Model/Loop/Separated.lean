module

public import UniqueCFT.Model.Loop.Dual
public import UniqueCFT.Entropy.Curve.Separated

/-! On separated open regions, duality at both ends gives convergence
of the mean mutual information along the original physical sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {U V : Set ℂ}

theorem pair_limit (h : FixedArmLimit hμ hR α t)
    (hu : IsOpen U) (hb : Bornology.IsBounded U) (hv : IsOpen V)
    (hc : Bornology.IsBounded V) (hd : Disjoint (closure U) (closure V))
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) U)
    (he' : Curve.Exact (planeNet (completedGround hμ hR).net) V) :
    Curve.Converges (fun n => Curve.pairMean (planeEntropy ν) (exp (t n)) U V)
      (ENNReal.ofReal (mutualInfo (GNS.vacuum R) (planeNet (completedGround hμ hR).net U)
        (planeNet (completedGround hμ hR).net V))) :=
  h.pairs.limit (GNS.vacuum_information R) (GNS.completed_local hμ hR)
    (Entropy.Isolated.planeNet_openLimit _) (GNS.completed_exterior_finite hμ hR)
    hu hb hv hc hd he he'

end UniqueCFT.FixedArmLimit
end
