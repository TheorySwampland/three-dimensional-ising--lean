module

public import UniqueCFT.Model.Loop.ContactLimit
public import UniqueCFT.Model.Loop.ContactUnitLimit

/-! Contact on any two columns with the same fixed field law. All
nine cut limits are supplied by the actual unit-circle construction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter Real Entropy Entropy.Pulse GNS.Spectrum Selection
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t u : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P : AngularProfile}
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : AngularProbe P Ξ}

theorem contact_difference_limit (h : FixedArmLimit hμ hR α t) (k : FixedArmLimit hμ hR α u)
    (hl : Q.localRadii) (hα : 0 < α) (d : LoopData P (planeEntropy ν) (log 2)) :
    Tendsto (fun n => (Q.column d (t n)).contact - (Q.column d (u n)).contact) atTop (𝓝 0) :=
  h.contact_difference_of_unit k hl hα d (GNS.unit_contact_cuts hμ hR hα)

end UniqueCFT.FixedArmLimit
end
