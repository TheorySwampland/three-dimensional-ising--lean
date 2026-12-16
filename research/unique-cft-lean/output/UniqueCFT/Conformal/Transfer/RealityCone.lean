module

public import UniqueCFT.Conformal.Transfer.RealityTransport
public import UniqueCFT.Conformal.Diamond.Completed
public import UniqueCFT.Conformal.Spectrum.Center
import Mathlib.Tactic.Ring

/-! Reflection in time interchanges diamonds with opposite central
times. Only the represented plane net and translation covariance of
the completed net are needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Entropy.PulseWord.Algebra Entropy.Planar
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum GNS.Spectrum.Wick UniqueCFT.Modular.Bisognano
open UniqueCFT.Geometry
open Diamond.Future

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem timeConjugation_translate (t : ℝ) (M : VonNeumannAlgebra (GNS.space R)) :
    (timeConjugation hμ hR).image
      (Wedge.conjugate (GNS.translationUnitary R (t • Diamond.time)) M) =
      Wedge.conjugate (GNS.translationUnitary R ((-t) • Diamond.time))
        ((timeConjugation hμ hR).image M) :=
  image_represent (timeConjugation hμ hR) (timeConjugation hμ hR)
    (GNS.translationUnitary R (t • Diamond.time))
    (GNS.translationUnitary R ((-t) • Diamond.time)) (reverse_time hμ hR t) M

variable (D : Records μ) (hp : Completion.PlaneLocal (ground hμ hR).net
    (represent (orientedPlane hμ hR) ∘ D.openNet))

include D hp

theorem timeConjugation_center (t r : ℝ) :
    (timeConjugation hμ hR).image (completed hμ hR (t-r) (2*r)) =
      completed hμ hR (-t-r) (2*r) := by
  rw [show t-r = -r+t by ring,show -t-r = -r+ -t by ring,
    ← completed_time,← completed_time,center_disk hμ hR D hp,
    timeConjugation_translate,timeConjugation_plane]

theorem timeConjugation_diamond (r : ℝ) :
    (timeConjugation hμ hR).image (completed hμ hR (r/2-r) (2*r)) =
      completed hμ hR (-r/2-r) (2*r) := by
  rw [timeConjugation_center hμ hR D hp,neg_div]

end UniqueCFT.StripWindow.Interior
end
