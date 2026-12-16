module

public import UniqueCFT.Conformal.Domain.FutureBorchers
public import UniqueCFT.Conformal.Diamond.ConePhysical
public import UniqueCFT.Conformal.Diamond.Future
public import UniqueCFT.Conformal.Modular.Tomita

/-! Scaling by the actual modular group of the magnetic future cone.
All spacetime displacements are allowed and the real parameter is
logarithmic length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Geometry.Wedge (Motion conjugate)
open Diamond.Future (coneGroup)

variable {R : WightmanFamily 2} {μ : FieldLaw}

theorem future_translation (h : StandardAt (futureAlgebra R) (GNS.vacuum R))
    (s : ℝ) (x : Point 2) (ξ : GNS.space R) :
    Modular.unitary (standard h.1 h.2) s (GNS.translation R x ξ) =
      GNS.translation R (Real.exp s • x) (Modular.unitary (standard h.1 h.2) s ξ) :=
  modular_translation h (Diamond.Future.half R) s x ξ

variable (hR : IsWightmanReconstruction μ R)
    (hc : Cyclic (futureAlgebra R).commutant (GNS.vacuum R))

def coneMotion : ℝ → Motion (GNS.space R) :=
  Modular.unitary (standard (Diamond.Future.cyclic hR) hc)

theorem coneMotion_apply (s : ℝ) (ξ : GNS.space R) :
    coneMotion hR hc s ξ = (coneGroup hR hc).U s ξ := rfl

theorem coneMotion_vacuum (s : ℝ) : coneMotion hR hc s (GNS.vacuum R) = GNS.vacuum R :=
  unitary_vacuum (Diamond.Future.cyclic hR) hc s

theorem coneMotion_conjugate (s : ℝ) :
    conjugate (coneMotion hR hc s) (futureAlgebra R) = futureAlgebra R :=
  automorphism (Diamond.Future.cyclic hR) hc s

theorem coneMotion_translation (s : ℝ) (x : Point 2) (ξ : GNS.space R) :
    coneMotion hR hc s (GNS.translation R x ξ) =
      GNS.translation R (Real.exp s • x) (coneMotion hR hc s ξ) :=
  future_translation ⟨Diamond.Future.cyclic hR,hc⟩ s x ξ

theorem cone_translation (s : ℝ) (x : Point 2) (ξ : GNS.space R) :
    (coneGroup hR hc).U s (GNS.translation R x ξ) =
      GNS.translation R (Real.exp s • x) ((coneGroup hR hc).U s ξ) :=
  coneMotion_translation hR hc s x ξ

end UniqueCFT.Magnetic
end
