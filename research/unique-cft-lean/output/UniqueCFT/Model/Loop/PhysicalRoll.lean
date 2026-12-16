module

public import UniqueCFT.Model.Loop.Across
public import UniqueCFT.Model.Loop.GuardTransfer
public import UniqueCFT.Model.Loop.Rolls

/-! Both cap estimates on the original lattice sequence. The fixed
arm limit determines the exterior record and the two guarded wings.
No transfer hypothesis remains for either measurement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Selection Selection.Loop GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t u : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}

theorem physical_collar (f : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (H : LoopData P (planeEntropy ν) (log 2)) (hQ : Q.Centered) :
    Q.CollarBound H t :=
  f.collar hα (f.guard_transfer hα) (fun _ h => h.unit_across hα) H hQ

theorem physical_rolls (f : FixedArmLimit hμ hR α t) (g : FixedArmLimit hμ hR α u)
    (hα : 0 < α) (H : LoopData P (planeEntropy ν) (log 2)) (hQ : Q.Centered) :
    Geometry.Collar.Rolls atTop (Q.column H ∘ t) (Q.column H ∘ u) :=
  f.rolls g hα (f.guard_transfer hα) (fun _ h => h.unit_across hα) H hQ

end UniqueCFT.FixedArmLimit
end
