module

public import UniqueCFT.Model.Loop.Stationary
public import UniqueCFT.Model.Loop.Join.Repair
public import UniqueCFT.Model.Loop.PhysicalRoll
public import UniqueCFT.Model.Loop.ContactUnitLimit
public import UniqueCFT.Model.Loop.ContactLimit
public import UniqueCFT.Selection.Loop.Repair.Tight

/-! One common test supplies both endpoints. The lower contact
chooses its aperture multiplier, while the other seven signed
readings and the four interiors use precisely that multiplier. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.EndpointTransfer

open Filter Set MeasureTheory Real Entropy Entropy.Sweep
open Selection Selection.Loop Selection.FiniteArm GNS.Spectrum FixedArmLimit
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : AngularProfile}
    {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {T : ℕ → ℕ} {A q c C : ℝ}

abbrev Lower (Q : AngularProbe P Ω) (d : LoopData P (planeEntropy ν) (log 2)) (t : ℕ → ℝ) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ m ∈ ({K,2*K} : Set ℝ), ∀ b : RepairAperture P,
    b.angle =ᶠ[atTop] (fun i => m * P.scale i) →
    VanishingMajorant iteratedTail (Q.law t) (Q.lowerPrice d b t)

theorem of_windows (d : LoopData P (planeEntropy ν) (log 2)) (hQ : Q.Tight)
    (ha : AngularProbe.ArmBudget ν P C)
    (hw : WorkControl P T A q c (fun i => pairWork ν (P.scale i)))
    (hu : ∀ {μ : FieldLaw} {a t : ℕ → ℝ} {R : WightmanFamily 2}
      {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R},
      FixedArmLimit hμ hR P.α t → SpliceControl hμ hR P.α)
    (hlow : ∀ {μ : FieldLaw} {a t : ℕ → ℝ} {R : WightmanFamily 2}
      {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R},
      FixedArmLimit hμ hR P.α t → Lower Q d t) :
    EndpointTransfer ν p Q d T C where
  shape h hr he := h.shape_of_splice P.kernel d hQ.localRadii hQ.innerSupport ha hr he hw
    (hu h) (hlow h) (h.physical_collar P.kernel d hQ.toCentered)
  contact h g := h.contact_difference_of_unit g hQ.localRadii P.kernel d
    (GNS.unit_contact_cuts _ _ P.kernel)
  roll h g := h.physical_rolls g P.kernel d hQ.toCentered

end UniqueCFT.EndpointTransfer
end
