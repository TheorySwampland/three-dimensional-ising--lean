module

public import UniqueCFT.Analysis.Modular.Smooth
public import UniqueCFT.Conformal.Modular.Generation
public import UniqueCFT.Conformal.Modular.Local

/-! Modular automorphism and commutant conjugation for a concrete
von Neumann algebra with cyclic vacuum on both sides. The flow is the
one constructed from the two real graph projections, with generator
-log Δ / (2π). All domain estimates use this same flow. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Geometry.Wedge Diamond Diamond.Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E}

/-- The canonical one-parameter group acts on the algebra by
automorphisms. -/
theorem automorphism (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (t : ℝ) :
    conjugate (unitary (standard h h') t) M = M :=
  (smoothCore h h').automorphism t

/-- The canonical polar antiunitary identifies the full commutant. -/
theorem conjugation_image (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    (modularConjugation (standard h h')).image M = M.commutant :=
  (smoothCore h h').conjugation_image

/-- The concrete commutant in the real-linear action stays invariant. -/
theorem stable (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    Stable (standard h h') (realFamily M.commutant) :=
  stable_commutant h h' (automorphism h h')

/-- No algebraic hypothesis beyond the two cyclicity conditions is
needed to instantiate the modular action used on field words. -/
def tomita (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) : ModularAction E :=
  localAction h h' (automorphism h h')

def tomitaResolution (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    Resolution (tomita h h') :=
  localResolution h h' (automorphism h h')

def tomitaSplit (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    Split (tomitaResolution h h') :=
  localSplit h h' (automorphism h h')

def tomitaComplexAction (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    ComplexAction (tomita h h') :=
  localComplexAction h h' (automorphism h h')

theorem tomita_local_bound (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    EdgeBound (tomitaSplit h h').minus (vacuumPairs M Ω) := local_edge h h'

theorem tomita_commutant_bound (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    EdgeBound (tomitaSplit h h').plus (vacuumPairs M.commutant Ω) := commutant_edge h h'

end UniqueCFT.Modular
end
