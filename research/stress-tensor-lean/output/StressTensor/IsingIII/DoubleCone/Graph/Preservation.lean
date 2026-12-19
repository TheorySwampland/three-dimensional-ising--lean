module

public import StressTensor.IsingIII.DoubleCone.Graph.Core
public import StressTensor.IsingIII.RealTime.Schur.Vacuum
public import UniqueCFT.Entropy.Planar.Equivalence

/-! Covariance of graph preservation and affiliation. The input and
output use the same unitary, so bounded operators act by conjugation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Graph

open UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.Planar
open StressTensor.IsingIII.RealTime.Schur

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {V : E ≃ₗᵢ[ℂ] E} {G H : Submodule ℂ (E × E)} {S T : E →ₗ.[ℂ] E}
    {M N : VonNeumannAlgebra E}

/-- A bounded operator preserves both coordinates of every graph pair. -/
def Preserves (G : Submodule ℂ (E × E)) (A : E →L[ℂ] E) : Prop :=
  ∀ z ∈ G, (A z.1, A z.2) ∈ G

theorem Transport.preserve (h : Transport V G H) {A : E →L[ℂ] E} (ha : Preserves G A) :
    Preserves H (V.conjStarAlgEquiv A) := by
  rintro ⟨x, y⟩ hz
  exact (h _ _).mp (ha (V.symm x, V.symm y) ((h.symm x y).mp hz))

theorem Transport.preserve_iff (h : Transport V G H) (A : E →L[ℂ] E) :
    Preserves G A ↔ Preserves H (V.conjStarAlgEquiv A) := by
  refine ⟨fun ha => h.preserve ha, fun ha => ?_⟩
  have hb := h.symm.preserve ha
  change Preserves G (V.conjStarAlgEquiv.symm (V.conjStarAlgEquiv A)) at hb
  rwa [StarAlgEquiv.symm_apply_apply] at hb

omit [CompleteSpace E] in
theorem preserves_double (T : E →ₗ.[ℂ] E) (A : E →L[ℂ] E) :
    Preserves T.graph A ↔
      ∀ z ∈ SymmetricGraph.graph T, Double.diag A z ∈ SymmetricGraph.graph T := by
  constructor
  · intro h z hz
    exact h z.ofLp hz
  · rintro h ⟨x, y⟩ hz
    exact h (Double.pair x y) hz

theorem Transport.double_iff (h : Transport V S.graph T.graph) (A : E →L[ℂ] E) :
    (∀ z ∈ SymmetricGraph.graph S, Double.diag A z ∈ SymmetricGraph.graph S) ↔
      ∀ z ∈ SymmetricGraph.graph T, Double.diag (V.conjStarAlgEquiv A) z ∈ SymmetricGraph.graph T := by
  rw [← preserves_double, ← preserves_double, h.preserve_iff]

/-- The ordinary product graph version of the Schur affiliation condition. -/
theorem affiliated_iff_preserves (T : E →ₗ.[ℂ] E) (M : VonNeumannAlgebra E) :
    SymmetricGraph.Affiliated (SymmetricGraph.graph T) M ↔
      ∀ A ∈ M.commutant, Preserves T.graph A := by
  simp only [SymmetricGraph.Affiliated, preserves_double]

theorem Transport.affiliated_represent (h : Transport V S.graph T.graph)
    (M : VonNeumannAlgebra E) :
    SymmetricGraph.Affiliated (SymmetricGraph.graph S) M ↔
      SymmetricGraph.Affiliated (SymmetricGraph.graph T) (represent V M) := by
  rw [affiliated_iff_preserves, affiliated_iff_preserves, represent_commutant]
  constructor
  · intro ha B hB
    have hp := h.preserve (ha _ ((mem_represent V).mp hB))
    rwa [StarAlgEquiv.apply_symm_apply] at hp
  · intro hb A hA
    exact (h.preserve_iff A).mpr (hb _ (represent_mem V hA))

/-- The affiliation of the closed operator can be pulled back using only
the correspondence of the bounded local algebras. -/
theorem Transport.affiliated_iff (h : Transport V S.graph T.graph)
    (hM : ∀ A : E →L[ℂ] E, V.conjStarAlgEquiv A ∈ N ↔ A ∈ M) :
    SymmetricGraph.Affiliated (SymmetricGraph.graph S) M ↔
      SymmetricGraph.Affiliated (SymmetricGraph.graph T) N := by
  have he : N = represent V M := by
    apply VonNeumannAlgebra.ext
    intro B
    rw [mem_represent, ← hM, StarAlgEquiv.apply_symm_apply]
  rw [he, h.affiliated_represent]

end StressTensor.IsingIII.DoubleCone.Graph
end
