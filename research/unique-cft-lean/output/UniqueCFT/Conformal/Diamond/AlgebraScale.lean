module

public import UniqueCFT.Conformal.Diamond.DilationAction
public import UniqueCFT.Conformal.Domain.LocalAlgebra

/-! Covariance of a local algebra under field dilation implies covariance
of its modular dynamics by transport of the standard real subspace.
Only positive radii enter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}

/-- Covariance of centered algebras under physical dilations. -/
def AlgebraScale (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (N : ℝ → Domain.LocalAlgebra (GNS.vacuum R)) : Prop :=
  ∀ c h : ℝ, 0 < c → 0 < h →
    Geometry.Wedge.conjugate (dilationUnitary hR hs h) (N c).algebra = (N (c*h)).algebra

/-- The corresponding intertwining law for real modular orbits. -/
def OrbitScale (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (M : ℝ → ModularAction (GNS.space R)) : Prop :=
  ∀ c h : ℝ, 0 < c → 0 < h → ∀ (t : ℝ) (ξ : GNS.space R),
    (M (c*h)).V t (changeWidth hR hs h ξ) = changeWidth hR hs h ((M c).V t ξ)

variable {hR : IsWightmanReconstruction μ R} {hs : IsScaleCovariant μ Δ}
    {N : ℝ → Domain.LocalAlgebra (GNS.vacuum R)}

theorem AlgebraScale.orbitScale (ha : AlgebraScale hR hs N) :
    OrbitScale hR hs (fun r => (N r).action) := by
  intro c h hc hh t ξ
  let U := dilationUnitary hR hs h
  let A := N c
  let B := N (c*h)
  have he : Modular.unitary (Modular.standard B.cyclic B.dual) t =
      U * Modular.unitary (Modular.standard A.cyclic A.dual) t * U⁻¹ :=
    Modular.unitary_covariant A.cyclic A.dual (ha c h hc hh)
      (dilationUnitary_vacuum hR hs h) B.cyclic B.dual t
  change B.action.V t (h ^ (-Δ) • U ξ) = h ^ (-Δ) • U (A.action.V t ξ)
  rw [map_smul]
  congr 1
  change Modular.unitary (Modular.standard B.cyclic B.dual) t (U ξ) = _
  rw [he]
  change U (Modular.unitary (Modular.standard A.cyclic A.dual) t (U.symm (U ξ))) = _
  rw [U.symm_apply_apply]
  rfl

end UniqueCFT.Diamond
end
