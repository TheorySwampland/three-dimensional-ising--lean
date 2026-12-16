module

public import UniqueCFT.Field.GNS.Continuity
public import OSReconstruction.vNA.Unbounded.StoneTheorem

/-! The strongly continuous unitary group of translations on a line.
The time direction is a parameter, allowing the same construction in
nearby boosted frames. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom

variable {d : ℕ} [NeZero d] (R : WightmanFamily d)

/-- The OS Stone group on the actual GNS Hilbert space. -/
def timeGroup (e : Point d) : OneParameterUnitaryGroup (space R) where
  U t := translation R (t • e)
  unitary_left t := translation_unitary_left R (t • e)
  unitary_right t := translation_unitary_right R (t • e)
  zero := by rw [zero_smul, translation_zero]
  add s t := by rw [add_smul, translation_add]
  continuous ξ := (continuous_translation R ξ).comp (continuous_id.smul continuous_const)

theorem timeGroup_apply (e : Point d) (t : ℝ) (ξ : space R) :
    (timeGroup R e).U t ξ = translation R (t • e) ξ := rfl

theorem timeGroup_vector (e : Point d) (t : ℝ) (u : List (Letter d)) :
    (timeGroup R e).U t (vector R u) = vector R (u.map (shift (t • e))) :=
  translation_vector R _ _

theorem timeGroup_vacuum (e : Point d) (t : ℝ) :
    (timeGroup R e).U t (vacuum R) = vacuum R := translation_vacuum R _

end UniqueCFT.GNS
end
