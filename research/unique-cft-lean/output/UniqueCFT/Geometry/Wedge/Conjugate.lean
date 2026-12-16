module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Unitary conjugation on concrete von Neumann algebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Motion (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H ≃ₗᵢ[ℂ] H

private theorem pull_centralizer (u : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (S : Set (H →L[ℂ] H)) :
    Set.centralizer (u ⁻¹' S) = u ⁻¹' (Set.centralizer S) := by
  ext A
  constructor
  · intro h B hB
    obtain ⟨C, rfl⟩ : ∃ C, u C = B := ⟨u.symm B, u.apply_symm_apply _⟩
    have he := congrArg u (h C hB)
    simpa only [map_mul] using he
  · intro h B hB
    apply u.injective
    rw [map_mul, map_mul]
    exact h (u B) hB

/-- The algebra u M u⁻¹. -/
def conjugate (u : Motion H) (M : VonNeumannAlgebra H) : VonNeumannAlgebra H where
  toStarSubalgebra := M.toStarSubalgebra.comap (u.conjStarAlgEquiv.symm.toStarAlgHom)
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (u.conjStarAlgEquiv.symm ⁻¹' (M : Set (H →L[ℂ] H)))) =
      u.conjStarAlgEquiv.symm ⁻¹' (M : Set (H →L[ℂ] H))
    rw [pull_centralizer, pull_centralizer, VonNeumannAlgebra.centralizer_centralizer]

theorem mem_conjugate {u : Motion H} {M : VonNeumannAlgebra H} {A : H →L[ℂ] H} :
    A ∈ conjugate u M ↔ u.conjStarAlgEquiv.symm A ∈ M := Iff.rfl

theorem coe_conjugate (u : Motion H) (M : VonNeumannAlgebra H) :
    (conjugate u M : Set (H →L[ℂ] H)) =
      u.conjStarAlgEquiv.symm ⁻¹' (M : Set (H →L[ℂ] H)) :=
  Set.ext fun _ => mem_conjugate

theorem conjugate_mono (u : Motion H) : Monotone (conjugate u) :=
  fun _ _ h _ ha => mem_conjugate.mpr (h (mem_conjugate.mp ha))

theorem conjugate_mul (u v : Motion H) (M : VonNeumannAlgebra H) :
    conjugate (u * v) M = conjugate u (conjugate v M) := by
  apply VonNeumannAlgebra.ext
  intro x
  simp only [mem_conjugate]
  rfl

theorem conjugate_one (M : VonNeumannAlgebra H) : conjugate 1 M = M := by
  apply VonNeumannAlgebra.ext
  intro x
  rw [mem_conjugate]
  rfl

theorem conjugate_inv (u : Motion H) (M : VonNeumannAlgebra H) :
    conjugate u⁻¹ (conjugate u M) = M := by
  rw [← conjugate_mul, inv_mul_cancel, conjugate_one]

theorem conjugate_le {u : Motion H} {M N : VonNeumannAlgebra H} :
    conjugate u M ≤ N ↔ M ≤ conjugate u⁻¹ N := by
  constructor
  · intro h
    simpa only [conjugate_inv] using conjugate_mono u⁻¹ h
  · intro h
    simpa only [← conjugate_mul, mul_inv_cancel, conjugate_one] using conjugate_mono u h

theorem conjugate_commutant (u : Motion H) (M : VonNeumannAlgebra H) :
    (conjugate u M).commutant = conjugate u M.commutant := by
  apply SetLike.coe_injective
  rw [VonNeumannAlgebra.coe_commutant, coe_conjugate, coe_conjugate,
    VonNeumannAlgebra.coe_commutant, pull_centralizer]

end UniqueCFT.Geometry.Wedge
end
