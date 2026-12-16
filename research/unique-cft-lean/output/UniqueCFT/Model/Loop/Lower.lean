module

public import UniqueCFT.Model.Loop.Pair
public import UniqueCFT.Entropy.Curve.Lower

/-! Conditional information on the actual Ising planes. Only the
conditioning region is contracted. There is no positive-gap condition
on either arm, even at a shared point on the conditioning disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Real Metric

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α r : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {B U V W : Set ℂ} {c : ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem curve_lower (hw : Curve.Windows B U V)
    (hb : Curve.UpperAt (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B) :
    Curve.Lower (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V :=
  h.pairs.lower_at (GNS.vacuum_information R).unit (GNS.completed_local hμ hR)
    (GNS.completed_cover hμ hR _) (planeEntropy_submodular ν) (fun _ => exp_pos _) hw hb

theorem curve_lower_of_inset (hw : Curve.Windows B U V) (hi : Curve.Inset B c) :
    Curve.Lower (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V :=
  h.curve_lower hw (h.upper_at hw.base_window hw.base hw.base_bound rfl rfl hi)

theorem disk_lower (hr : 0 < r) (hw : Curve.Windows (ball c r) U V) :
    Curve.Lower (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ball c r) U V :=
  h.curve_lower hw (h.upper_disk hr)

end UniqueCFT.FixedArmLimit
end
