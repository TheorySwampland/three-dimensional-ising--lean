module

public import UniqueCFT.Conformal.Spectrum.CompletedKinematics
public import UniqueCFT.Conformal.Diamond.CompletedProbe

/-! Probe vectors in a frame based at either endpoint of the time
axis. Reflection in the wedge reverses the null angle as well as time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom GNS.Spectrum

variable (R : WightmanFamily 2)

def shiftVector (T : ℝ) (ξ : GNS.space R) :=
  (GNS.translationUnitary R (T • Diamond.time))⁻¹ ξ

def pastVector (T : ℝ) (ξ : GNS.space R) :=
  (wedgeConjugation R).act (shiftVector R T ξ)

theorem shiftVector_apply (T : ℝ) (ξ : GNS.space R) :
    GNS.translationUnitary R (T • Diamond.time) (shiftVector R T ξ) = ξ :=
  LinearIsometryEquiv.apply_symm_apply _ _

end UniqueCFT.Cap
end
