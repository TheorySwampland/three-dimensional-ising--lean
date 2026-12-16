module

public import UniqueCFT.Conformal.Domain.FutureBorchers
public import UniqueCFT.Conformal.Diamond.Completed
public import UniqueCFT.Conformal.Modular.Tomita

/-! The future cone of the completed local net satisfies the same
Borchers relation as the magnetic net. The group here is built
from the completed algebra itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory UniqueCFT.Modular
open Geometry.Wedge (Motion conjugate)
open Diamond.Future (whole whole_cyclic whole_half)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)
    (hc : Cyclic (whole hμ hR).commutant (GNS.vacuum R))

def wholeMotion : ℝ → Motion (GNS.space R) :=
  Modular.unitary (standard (whole_cyclic hμ hR) hc)

theorem wholeMotion_apply (s : ℝ) (ξ : GNS.space R) :
    wholeMotion hμ hR hc s ξ = (group (standard (whole_cyclic hμ hR) hc)).U s ξ := rfl

theorem wholeMotion_vacuum (s : ℝ) :
    wholeMotion hμ hR hc s (GNS.vacuum R) = GNS.vacuum R :=
  unitary_vacuum (whole_cyclic hμ hR) hc s

theorem wholeMotion_conjugate (s : ℝ) :
    conjugate (wholeMotion hμ hR hc s) (whole hμ hR) = whole hμ hR :=
  automorphism (whole_cyclic hμ hR) hc s

theorem wholeMotion_translation (s : ℝ) (x : Point 2) (ξ : GNS.space R) :
    wholeMotion hμ hR hc s (GNS.translation R x ξ) =
      GNS.translation R (Real.exp s • x) (wholeMotion hμ hR hc s ξ) :=
  modular_translation ⟨whole_cyclic hμ hR,hc⟩ (whole_half hμ hR) s x ξ

theorem whole_translation (s : ℝ) (x : Point 2) (ξ : GNS.space R) :
    (group (standard (whole_cyclic hμ hR) hc)).U s (GNS.translation R x ξ) =
      GNS.translation R (Real.exp s • x) ((group (standard (whole_cyclic hμ hR) hc)).U s ξ) :=
  wholeMotion_translation hμ hR hc s x ξ

theorem future_le_whole : futureAlgebra R ≤ whole hμ hR :=
  Diamond.Future.original_le_completed hμ hR _

theorem whole_past_stable : PastStable (GNS.Spectrum.Edge.clock R) (whole hμ hR) :=
  past_stable_of_half (whole_half hμ hR)

end UniqueCFT.Magnetic
end
