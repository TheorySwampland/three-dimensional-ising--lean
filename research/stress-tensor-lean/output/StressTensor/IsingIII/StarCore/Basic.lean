module

public import StressTensor.IsingIII.FieldIdentity.Polynomial

/-! Local magnetic polynomials and their adjoints acting on the vacuum.
Both entries of each pair use the same word and coefficient, with the
coefficient conjugated and the order reversed in the second entry. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open UniqueCFT UniqueCFT.GNS.Spectrum QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D
open scoped ComplexConjugate InnerProductSpace

def pairSpan (R : WightmanFamily 2) (O : Set (Point 2)) :
    Submodule ℝ (GNS.space R × GNS.space R) :=
  Submodule.span ℝ {p | ∃ (c : ℂ) (u : List RealTest), FieldIdentity.LocalWord O u ∧
    p = (c • GNS.vector R u, conj c • GNS.vector R u.reverse)}

/-- Testing the two vectors against every self-adjoint element of the
commutant of the original magnetic algebra suffices for simultaneous
local magnetic approximation. -/
def HasPairCore (R : WightmanFamily 2) (O : Set (Point 2)) : Prop :=
  ∀ x y : GNS.space R,
    (∀ B ∈ (Edge.localAlg R O).commutant, IsSelfAdjoint B →
      ⟪B (GNS.vacuum R), x⟫_ℂ = ⟪y, B (GNS.vacuum R)⟫_ℂ) →
    (x, y) ∈ (pairSpan R O).topologicalClosure

variable {O P : Set (Point 2)} (R : WightmanFamily 2)

theorem pair_mem {u : List RealTest} (hu : FieldIdentity.LocalWord O u) (c : ℂ) :
    (c • GNS.vector R u, conj c • GNS.vector R u.reverse) ∈ pairSpan R O :=
  Submodule.subset_span ⟨c, u, hu, rfl⟩

theorem pairSpan_mono (h : O ⊆ P) : pairSpan R O ≤ pairSpan R P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨c, u, hu, rfl⟩
  exact pair_mem R (u := u) (fun f hf => ⟨(hu f hf).1, (hu f hf).2.trans h⟩) c

end StressTensor.IsingIII.StarCore
end
