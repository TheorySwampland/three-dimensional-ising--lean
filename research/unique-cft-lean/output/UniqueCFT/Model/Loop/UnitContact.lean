module

public import UniqueCFT.Model.Loop.ContactActual
public import UniqueCFT.Model.Loop.RollShift

/-! The unit-radius comparison allows a countable exceptional family
of relative widths. At each remaining width all rational perturbations
of the radius use the same translated column. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open MeasureTheory Real Set Entropy Entropy.Sweep.ArcLoop
open Entropy.Sweep.Inner.Saturation Entropy.Pulse Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2}

def UnitContactCuts (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (α : ℝ) : Prop :=
  ∀ v, FixedArmLimit hμ hR α v →
    (∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν v (unitContact hμ hR) r) →
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ q ∈ Ioo (1/4:ℝ) (2/3), q ∉ Z → ∀ d : ℝ, 0 < d →
      (∀ z : ℚ, 0 < q + z → AtRadius ν (fun i => v i + log d) (unitContact hμ hR) (q + z)) →
      ContactCuts (planeEntropy ν) (exp ∘ (fun i => v i + log d))
        (vacuum R) (planeNet (completedGround hμ hR).net) (1-q) q

end UniqueCFT.GNS
end
