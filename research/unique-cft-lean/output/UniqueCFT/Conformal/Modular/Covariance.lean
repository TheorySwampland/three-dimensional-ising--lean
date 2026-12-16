module

public import UniqueCFT.Analysis.Modular.Invariant
public import UniqueCFT.Analysis.Modular.Algebra
public import UniqueCFT.Analysis.Modular.Vacuum
public import UniqueCFT.Geometry.Wedge.Conjugate

/-! The modular group is covariant under an arbitrary unitary conjugating
the algebra and the vacuum. The argument first transports the real
orthogonal projections and then uses their bounded calculus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Geometry.Wedge Complex ClosedSubmodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {K L : ClosedSubmodule ℝ E} {S T : StandardSubspace E} {U : Motion E}
    {M N : VonNeumannAlgebra E} {Ω : E}

/-- The modular group as a family of surjective complex isometries. -/
def unitary (S : StandardSubspace E) (t : ℝ) : Motion E where
  toLinearEquiv := {
    (motion S t).toLinearMap with
    invFun := motion S (-t)
    left_inv := fun x => (motion_add S (-t) t x).symm.trans (by rw [neg_add_cancel, motion_zero])
    right_inv := fun x => (motion_add S t (-t) x).symm.trans (by rw [add_neg_cancel, motion_zero]) }
  norm_map' := orbit_norm S t

theorem unitary_add (S : StandardSubspace E) (s t : ℝ) :
    unitary S (s+t) = unitary S s * unitary S t :=
  LinearIsometryEquiv.ext (motion_add S s t)

theorem unitary_zero (S : StandardSubspace E) : unitary S 0 = 1 :=
  LinearIsometryEquiv.ext (motion_zero S)

theorem unitary_neg (S : StandardSubspace E) (t : ℝ) :
    unitary S (-t) = (unitary S t)⁻¹ := LinearIsometryEquiv.ext fun _ => rfl

theorem unitary_vacuum (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (t : ℝ) :
    unitary (standard h h') t Ω = Ω :=
  motion_vacuum (S := standard h h') (vacuum_mem M Ω)
    (commutant_le M Ω (vacuum_mem M.commutant Ω)) t

private theorem proj_covariant (h : ∀ x, x ∈ K ↔ U x ∈ L) (x : E) :
    U (proj K x) = proj L (U x) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((h _).mp (proj_mem _ _))
  intro v hv
  obtain ⟨w, rfl⟩ := U.surjective v
  rw [← map_sub, inner_real_eq_re_inner, U.inner_map_map]
  exact Submodule.starProjection_inner_eq_zero x w (show w ∈ K.toSubmodule from (h w).mpr hv)

theorem transform_covariant (h : ∀ x, x ∈ S.toClosedSubmodule ↔ U x ∈ T.toClosedSubmodule)
    (x : E) : U (transform S x) = transform T (U x) := by
  have hi (y : E) : y ∈ S.toClosedSubmodule.mulI ↔ U y ∈ T.toClosedSubmodule.mulI := by
    rw [mem_mulI_iff, mem_mulI_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨U z, (h _).mp hz, map_smul _ _ _⟩
    · rintro ⟨z, hz, he⟩
      obtain ⟨w, rfl⟩ := U.surjective z
      exact ⟨w, (h _).mpr hz, U.injective (he.trans (map_smul _ _ _).symm)⟩
  rw [transform_apply, transform_apply, ← Complex.coe_smul, map_smul, Complex.coe_smul,
    map_add, proj_covariant h, proj_covariant hi]

theorem motion_covariant (h : ∀ x, x ∈ S.toClosedSubmodule ↔ U x ∈ T.toClosedSubmodule)
    (t : ℝ) (x : E) : U (motion S t x) = motion T t (U x) := by
  let B : E →L[ℝ] E := U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  apply intertwine_motion (S := S) (T := T) (B := B)
  intro n y
  change U (I • generator S n y) = I • generator T n (U y)
  rw [map_smul]
  exact congrArg (I • ·) (intertwine_cfc (B := B) (S := S) (T := T)
    (transform_covariant h) (frequency_continuous n) y)

private theorem localSpace_map (U : Motion E) (M : VonNeumannAlgebra E) (Ω : E)
    {x : E} (hx : x ∈ localSpace M Ω) : U x ∈ localSpace (conjugate U M) (U Ω) := by
  refine closure_minimal ?_ ((localSpace (conjugate U M) (U Ω)).isClosed.preimage U.continuous) hx
  rintro _ ⟨A,hA,ha,rfl⟩
  have hm : U.conjStarAlgEquiv A ∈ conjugate U M := by
    rw [mem_conjugate, StarAlgEquiv.symm_apply_apply]
    exact hA
  have hs : IsSelfAdjoint (U.conjStarAlgEquiv A) := by
    rw [IsSelfAdjoint, ← map_star, ha.star_eq]
  have he : U.conjStarAlgEquiv A (U Ω) = U (A Ω) := by
    change U (A (U.symm (U Ω))) = _
    rw [U.symm_apply_apply]
  change U (A Ω) ∈ localSpace (conjugate U M) (U Ω)
  rw [← he]
  exact selfAdjoint_mem hm hs _

theorem localSpace_covariant (U : Motion E) (M : VonNeumannAlgebra E) (Ω x : E) :
    x ∈ localSpace M Ω ↔ U x ∈ localSpace (conjugate U M) (U Ω) := by
  refine ⟨localSpace_map U M Ω, fun hx => ?_⟩
  have he := localSpace_map U⁻¹ (conjugate U M) (U Ω) hx
  rw [conjugate_inv] at he
  change U.symm (U x) ∈ localSpace M (U.symm (U Ω)) at he
  rwa [U.symm_apply_apply, U.symm_apply_apply] at he

/-- Modular covariance under simultaneous transport of algebra and
vacuum, expressed in the same unitary type as the wedge equations. -/
theorem unitary_covariant (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (he : conjugate U M = N) (hu : U Ω = Ω)
    (k : Cyclic N Ω) (k' : Cyclic N.commutant Ω) (t : ℝ) :
    unitary (standard k k') t = U * unitary (standard h h') t * U⁻¹ := by
  have hh (x) : x ∈ localSpace M Ω ↔ U x ∈ localSpace N Ω := by
    simpa only [he, hu] using localSpace_covariant U M Ω x
  apply LinearIsometryEquiv.ext
  intro x
  have ht := motion_covariant (U := U) (S := standard h h') (T := standard k k') hh t (U.symm x)
  rw [U.apply_symm_apply] at ht
  exact ht.symm

end UniqueCFT.Modular
end
