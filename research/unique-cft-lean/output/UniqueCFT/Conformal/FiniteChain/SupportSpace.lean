module

public import UniqueCFT.Conformal.FiniteChain.Corner
public import UniqueCFT.Entropy.WordFactor

/-!
# Left and right support spaces

Intersect the two closed vacuum orbits. The projection onto the
commutant orbit lies in the algebra, so left compression has a
representative in the original algebra, simultaneously for the
operator and its adjoint.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

open UniqueCFT.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Support

variable (M : VonNeumannAlgebra H) (Ω : H)

/-- Closed complex vacuum orbit. -/
def orbit : ClosedSubmodule ℂ H :=
  ⟨(orbitMap M Ω).range.topologicalClosure, isClosed_closure⟩

theorem orbit_mem {X : H →L[ℂ] H} (hX : X ∈ M) : X Ω ∈ orbit M Ω :=
  subset_closure (show X Ω ∈ ((orbitMap M Ω).range : Set H) from ⟨⟨X,hX⟩,rfl⟩)

theorem invariant {X : H →L[ℂ] H} (hX : X ∈ M) {x : H} (hx : x ∈ orbit M Ω) :
    X x ∈ orbit M Ω := by
  refine closure_minimal ?_ ((orbit M Ω).isClosed.preimage X.continuous) hx
  rintro _ ⟨A,rfl⟩
  exact orbit_mem M Ω (mul_mem hX A.property)

/-- Support projection of the vector functional on M. -/
def projection : H →L[ℂ] H := (orbit M.commutant Ω).toSubmodule.starProjection

theorem projection_mem : projection M Ω ∈ M := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).mpr
  intro X hX
  rw [Module.End.mem_invtSubmodule, Submodule.range_starProjection]
  exact fun _ hx => invariant M.commutant Ω hX hx

theorem projection_star : star (projection M Ω) = projection M Ω :=
  (isSelfAdjoint_starProjection _).star_eq

/-- Joint support of the two vacuum functionals. -/
def space : ClosedSubmodule ℂ H := orbit M Ω ⊓ orbit M.commutant Ω

theorem space_commutant : space M.commutant Ω = space M Ω := by
  rw [space, space, VonNeumannAlgebra.commutant_commutant, inf_comm]

theorem home : Ω ∈ space M Ω :=
  ⟨orbit_mem M Ω (one_mem M), orbit_mem M.commutant Ω (one_mem M.commutant)⟩

theorem projection_fixed {x} (hx : x ∈ space M Ω) : projection M Ω x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx.2

theorem preserve {X : H →L[ℂ] H} (hX : X ∈ M) (hd : ∃ B ∈ M.commutant, B Ω = X Ω)
    {x} (hx : x ∈ space M Ω) : X x ∈ space M Ω := by
  refine ⟨invariant M Ω hX hx.1, ?_⟩
  obtain ⟨B,hB,he⟩ := hd
  refine closure_minimal ?_ ((orbit M.commutant Ω).isClosed.preimage X.continuous) hx.2
  rintro _ ⟨A,rfl⟩
  change X (A.val Ω) ∈ orbit M.commutant Ω
  rw [← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.mp A.property X hX,
    mul_apply_eq_comp, ← he]
  exact orbit_mem M.commutant Ω (mul_mem A.property hB)

theorem compression {X : H →L[ℂ] H} (hX : X ∈ M) (v : space M Ω) :
    (compressTo (space M Ω) X v).val = projection M Ω (X v.val) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := (space M Ω).toSubmodule)
  · exact ⟨invariant M Ω (projection_mem M Ω) (invariant M Ω hX v.property.1),
      Submodule.starProjection_apply_mem _ _⟩
  · intro w hw
    exact Submodule.starProjection_inner_eq_zero (X v.val) w
      (show w ∈ (orbit M.commutant Ω).toSubmodule from hw.2)

theorem compress_star (K : ClosedSubmodule ℂ H) (X : H →L[ℂ] H) :
    star (compressTo K X) = compressTo K (star X) := by
  rw [compressTo, compressTo, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto,
    Submodule.adjoint_subtypeL]
  rfl

theorem restrict_action {X : H →L[ℂ] H} (hX : X ∈ M) :
    ∃ Z ∈ M, ∀ v : space M Ω, Z v.val = (compressTo (space M Ω) X v).val ∧
      star Z v.val = (star (compressTo (space M Ω) X) v).val := by
  have hp := projection_mem M Ω
  refine ⟨projection M Ω * X * projection M Ω, mul_mem (mul_mem hp hX) hp, fun v => ?_⟩
  constructor
  · rw [mul_apply_eq_comp, projection_fixed M Ω v.property, mul_apply_eq_comp,
      compression M Ω hX]
  · rw [star_mul, star_mul, projection_star, mul_apply_eq_comp, mul_apply_eq_comp,
      projection_fixed M Ω v.property, compress_star, compression M Ω (star_mem hX)]

theorem dual_action {Y : H →L[ℂ] H} (hY : Y ∈ M.commutant) :
    ∃ Z ∈ M.commutant, ∀ v : space M Ω, Z v.val = (compressTo (space M Ω) Y v).val := by
  have h := restrict_action M.commutant Ω hY
  rw [space_commutant] at h
  obtain ⟨Z,hZ,he⟩ := h
  exact ⟨Z,hZ,fun v => (he v).1⟩

end Support

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain
end
