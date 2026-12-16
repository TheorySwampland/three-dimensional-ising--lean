module

public import UniqueCFT.Analysis.Modular.Algebra
public import UniqueCFT.Entropy.WordVector

/-!
# A standard corner of a vacuum representation

The corner retains the original vector, even for a nonfaithful state.
We record only the compression and its strong-star density properties.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

open UniqueCFT.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Compression as a bounded operator on a closed subspace. -/
def compressTo (K : ClosedSubmodule ℂ H) (X : H →L[ℂ] H) : K →L[ℂ] K :=
  K.toSubmodule.orthogonalProjectionOnto.comp (X.comp K.toSubmodule.subtypeL)

/-- A cyclic and separating compression, with dense compressed image. -/
structure Corner (M : VonNeumannAlgebra H) (Ω : H) where
  K : ClosedSubmodule ℂ H
  home : Ω ∈ K
  algebra : VonNeumannAlgebra K
  cyclic : Cyclic algebra (⟨Ω,home⟩ : K)
  dual : Cyclic algebra.commutant (⟨Ω,home⟩ : K)
  mem' : ∀ X ∈ M, compressTo K X ∈ algebra
  approx' : ∀ Y ∈ algebra, ∀ {ι : Type} [Fintype ι] (x : ι → K) {ε : ℝ}, 0 < ε →
    ∃ X ∈ M, ∀ i, dist (compressTo K X (x i)) (Y (x i)) < ε ∧
      dist (star (compressTo K X) (x i)) (star Y (x i)) < ε
  preserve : ∀ {X}, X ∈ M → (∃ B ∈ M.commutant, B Ω = X Ω) → ∀ {x}, x ∈ K → X x ∈ K
  restrict' : ∀ X ∈ M, ∃ Z ∈ M, ∀ v : K, Z v.val = (compressTo K X v).val ∧
    star Z v.val = (star (compressTo K X) v).val

namespace Corner

variable {M : VonNeumannAlgebra H} {Ω : H} (c : Corner M Ω)

abbrev compress (X : H →L[ℂ] H) : c.K →L[ℂ] c.K := compressTo c.K X

theorem mem {X} (hx : X ∈ M) : c.compress X ∈ c.algebra := c.mem' X hx

theorem approx_family {Y} (hy : Y ∈ c.algebra) {ι : Type} [Fintype ι]
    (x : ι → c.K) {ε : ℝ} (he : 0 < ε) :
    ∃ X ∈ M, ∀ i, dist (c.compress X (x i)) (Y (x i)) < ε ∧
      dist (star (c.compress X) (x i)) (star Y (x i)) < ε :=
  c.approx' Y hy x he

theorem restrict_action {X} (hx : X ∈ M) :
    ∃ Z ∈ M, ∀ v : c.K, Z v.val = (c.compress X v).val ∧
      star Z v.val = (star (c.compress X) v).val := c.restrict' X hx

end Corner

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain
end
