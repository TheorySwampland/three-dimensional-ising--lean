module

public import UniqueCFT.Conformal.Domain.LocalAlgebra
public import UniqueCFT.Field.GNS.Unitary
public import UniqueCFT.Conformal.Modular.Limit.Base

/-! Vacuum-preserving transport of the local algebra and its actual
modular action. In particular every spatial or temporal translate is
again standard with a covariantly transported modular generator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Geometry.Wedge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω : E} (U : Geometry.Wedge.Motion E) (hu : U Ω = Ω)
    (N : Domain.LocalAlgebra Ω)

/-- Transport by a unitary preserving the vacuum. -/
def transportAlgebra : Domain.LocalAlgebra Ω where
  algebra := conjugate U N.algebra
  cyclic := Modular.cyclic_conjugate N.cyclic hu rfl
  dual := Modular.cyclic_conjugate N.dual hu (conjugate_commutant U N.algebra).symm
  stable t := by
    rw [Modular.unitary_covariant N.cyclic N.dual
      (show conjugate U N.algebra = conjugate U N.algebra from rfl) hu,
      conjugate_mul, conjugate_inv, conjugate_mul, N.stable t]

theorem transportAlgebra_action (t : ℝ) (x : E) :
    (transportAlgebra U hu N).action.V t (U x) = U (N.action.V t x) := by
  let B := transportAlgebra U hu N
  change Modular.unitary (Modular.standard B.cyclic B.dual) t (U x) = _
  rw [Modular.unitary_covariant N.cyclic N.dual
    (show conjugate U N.algebra = B.algebra from rfl) hu]
  change U (Modular.unitary (Modular.standard N.cyclic N.dual) t (U.symm (U x))) = _
  rw [U.symm_apply_apply]
  rfl

variable {R : WightmanFamily 2}

/-- The local algebra at the translated center. -/
def translateAlgebra (A : Domain.LocalAlgebra (GNS.vacuum R)) (x : Point 2) :
    Domain.LocalAlgebra (GNS.vacuum R) :=
  transportAlgebra (GNS.translationUnitary R x) (GNS.translationUnitary_vacuum R x) A

theorem translateAlgebra_action (A : Domain.LocalAlgebra (GNS.vacuum R)) (x : Point 2)
    (t : ℝ) (ξ : GNS.space R) :
    (translateAlgebra A x).action.V t ξ =
      GNS.translation R x (A.action.V t (GNS.translation R (-x) ξ)) := by
  have h := transportAlgebra_action (GNS.translationUnitary R x)
    (GNS.translationUnitary_vacuum R x) A t ((GNS.translationUnitary R x).symm ξ)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h

end UniqueCFT.Diamond
end
