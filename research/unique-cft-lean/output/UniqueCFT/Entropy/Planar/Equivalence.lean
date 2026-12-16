module

public import UniqueCFT.Geometry.Wedge.Conjugate

/-! Unitary change of Hilbert space. This lets the same algebra be
used in the probability realization and in the vacuum representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Geometry.Wedge

variable {H K E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem centralizer_pull (e : (K →L[ℂ] K) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (S : Set (H →L[ℂ] H)) : Set.centralizer (e ⁻¹' S) = e ⁻¹' (Set.centralizer S) := by
  ext x
  constructor
  · intro h y hy
    obtain ⟨z, rfl⟩ := e.surjective y
    exact (map_mul e z x).symm.trans ((congrArg e (h z hy)).trans (map_mul e x z))
  · intro h y hy
    apply e.injective
    rw [map_mul, map_mul]
    exact h (e y) hy

variable (e : H ≃ₗᵢ[ℂ] K) {A B : VonNeumannAlgebra H} {X : VonNeumannAlgebra K}

/-- The concrete von Neumann algebra on the target Hilbert space. -/
def represent (A : VonNeumannAlgebra H) : VonNeumannAlgebra K where
  toStarSubalgebra := A.toStarSubalgebra.comap e.conjStarAlgEquiv.symm.toStarAlgHom
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (e.conjStarAlgEquiv.symm ⁻¹' (A : Set _))) =
      e.conjStarAlgEquiv.symm ⁻¹' (A : Set _)
    rw [centralizer_pull, centralizer_pull, VonNeumannAlgebra.centralizer_centralizer]

theorem mem_represent {x : K →L[ℂ] K} :
    x ∈ represent e A ↔ e.conjStarAlgEquiv.symm x ∈ A := Iff.rfl

theorem represent_mem {x : H →L[ℂ] H} (hx : x ∈ A) :
    e.conjStarAlgEquiv x ∈ represent e A := by
  rwa [mem_represent, StarAlgEquiv.symm_apply_apply]

theorem represent_mono : Monotone (represent e) :=
  fun _ _ h _ hx => (mem_represent e).mpr (h ((mem_represent e).mp hx))

theorem represent_symm (A : VonNeumannAlgebra H) :
    represent e.symm (represent e A) = A := by
  apply VonNeumannAlgebra.ext
  intro x
  change e.conjStarAlgEquiv.symm (e.conjStarAlgEquiv x) ∈ A ↔ _
  rw [StarAlgEquiv.symm_apply_apply]

theorem represent_le : represent e A ≤ X ↔ A ≤ represent e.symm X := by
  constructor
  · intro h
    simpa only [represent_symm] using represent_mono e.symm h
  · intro h
    exact (represent_mono e h).trans (represent_symm e.symm X).le

theorem represent_commutant (A : VonNeumannAlgebra H) :
    (represent e A).commutant = represent e A.commutant := by
  apply SetLike.coe_injective
  rw [VonNeumannAlgebra.coe_commutant]
  change Set.centralizer (e.conjStarAlgEquiv.symm ⁻¹' (A : Set _)) =
    e.conjStarAlgEquiv.symm ⁻¹' (A.commutant : Set _)
  rw [VonNeumannAlgebra.coe_commutant, centralizer_pull]

theorem represent_trans (f : K ≃ₗᵢ[ℂ] E) (A : VonNeumannAlgebra H) :
    represent f (represent e A) = represent (e.trans f) A := by
  apply VonNeumannAlgebra.ext
  intro x
  rfl

/-- Order equivalence, in particular preserving the universal
properties used to define generated algebras. -/
def representation : VonNeumannAlgebra H ≃o VonNeumannAlgebra K where
  toFun := represent e
  invFun := represent e.symm
  left_inv := represent_symm e
  right_inv := represent_symm e.symm
  map_rel_iff' := by
    intro A B
    change represent e A ≤ represent e B ↔ A ≤ B
    rw [represent_le, represent_symm]

/-- The target-space unitary implementing a source-space motion. -/
def moveUnitary (u : Motion H) : Motion K := (e.symm.trans u).trans e

theorem represent_conjugate (u : Motion H) (A : VonNeumannAlgebra H) :
    represent e (conjugate u A) = conjugate (moveUnitary e u) (represent e A) := by
  change represent e (represent u A) = represent (moveUnitary e u) (represent e A)
  rw [represent_trans, represent_trans]
  congr 1
  apply LinearIsometryEquiv.ext
  intro x
  change e (u x) = e (u (e.symm (e x)))
  rw [e.symm_apply_apply]

end UniqueCFT.Entropy.Planar
end
