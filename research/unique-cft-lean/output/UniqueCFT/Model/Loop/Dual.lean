module

public import UniqueCFT.Model.Loop.Lower
public import UniqueCFT.Entropy.Curve.Dual
public import UniqueCFT.Lattice.Isolated.Lower

/-! Exact duality of a bounded conditioning region suffices for the
physical lower bound, even for two arms touching that region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Pulse Entropy.Planar GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {B U V : Set ℂ}

theorem GNS.completed_exterior_finite (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) :
    Entropy.Isolated.ExteriorFinite (vacuum R) (planeNet (completedGround hμ hR).net) := by
  intro X C hx hx' hc hc' hi
  let D := canonical (ν := ν) hμ
  rw [reconstructed_plane hμ hR,physicalPlane_eq hμ hR D,Function.comp_apply,Function.comp_apply,
    D.openNet_eq hx,D.openNet_eq hc,represent_commutant,← Wick.orientedPlane_vacuum hμ hR]
  exact (UniqueCFT.Isolated.finite D hμ hx hx' hc hc' hi).transport
    (Wick.orientedPlane hμ hR) (norm_vacuum _ _)

namespace FixedArmLimit

variable (h : FixedArmLimit hμ hR α t)
include h

theorem upper_exact (hb : Window B) (he : Curve.Exact (planeNet (completedGround hμ hR).net) B) :
    Curve.UpperAt (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B :=
  h.pairs.upper_of_exact (GNS.vacuum_information R) (GNS.completed_local hμ hR)
    (Entropy.Isolated.planeNet_openLimit _) (GNS.completed_exterior_finite hμ hR) hb he

theorem curve_lower_of_exact (hw : Curve.Windows B U V)
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) B) :
    Curve.Lower (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V :=
  h.curve_lower hw (h.upper_exact hw.base_window he)

end FixedArmLimit
end UniqueCFT
end
