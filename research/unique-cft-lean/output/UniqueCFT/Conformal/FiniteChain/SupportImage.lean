module

public import UniqueCFT.Conformal.FiniteChain.SupportSpace

/-!
# The compressed algebra and its commutant

The image is already a star algebra: products are represented by
inserting a support projection. Its bicommutant closure preserves all
finite strong-star tests. The compressed commutant sits on the opposite
side by lifting both operators before commuting them.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

open UniqueCFT.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Support

variable (M : VonNeumannAlgebra H) (Ω : H)

theorem compress_mul (X : H →L[ℂ] H) {Y : H →L[ℂ] H} (hY : Y ∈ M) :
    compressTo (space M Ω) (X * projection M Ω * Y) =
      compressTo (space M Ω) X * compressTo (space M Ω) Y := by
  apply ContinuousLinearMap.ext
  intro v
  change (space M Ω).toSubmodule.orthogonalProjectionOnto (X (projection M Ω (Y v.val))) =
    (space M Ω).toSubmodule.orthogonalProjectionOnto
      (X (compressTo (space M Ω) Y v).val)
  rw [compression M Ω hY]

theorem compress_identity (a : ℂ) :
    compressTo (space M Ω) (algebraMap ℂ (H →L[ℂ] H) a) =
      algebraMap ℂ (space M Ω →L[ℂ] space M Ω) a := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  rw [compression M Ω (M.toStarSubalgebra.algebraMap_mem a)]
  change projection M Ω (a • v.val) = a • v.val
  rw [map_smul, projection_fixed M Ω v.property]

/-- The image before bicommutant closure. -/
def image : StarSubalgebra ℂ (space M Ω →L[ℂ] space M Ω) where
  carrier := {Z | ∃ X ∈ M, compressTo (space M Ω) X = Z}
  add_mem' := by
    rintro _ _ ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩
    refine ⟨X+Y, add_mem hX hY, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    exact map_add (space M Ω).toSubmodule.orthogonalProjectionOnto (X v.val) (Y v.val)
  mul_mem' := by
    rintro _ _ ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩
    exact ⟨_, mul_mem (mul_mem hX (projection_mem M Ω)) hY, compress_mul M Ω X hY⟩
  star_mem' := by
    rintro _ ⟨X,hX,rfl⟩
    exact ⟨_, star_mem hX, (compress_star _ _).symm⟩
  algebraMap_mem' a := ⟨_, M.toStarSubalgebra.algebraMap_mem a, compress_identity M Ω a⟩

/-- The generated von Neumann algebra. -/
def algebra : VonNeumannAlgebra (space M Ω) :=
  let C : VonNeumannAlgebra (space M Ω) := {
    toStarSubalgebra := StarSubalgebra.centralizer ℂ
      (image M Ω : Set (space M Ω →L[ℂ] space M Ω))
    centralizer_centralizer' := by simp }
  C.commutant

theorem mem_iff {Z : space M Ω →L[ℂ] space M Ω} :
    Z ∈ algebra M Ω ↔
      Z ∈ (image M Ω : Set (space M Ω →L[ℂ] space M Ω)).centralizer.centralizer := by
  rw [← SetLike.mem_coe, algebra, VonNeumannAlgebra.coe_commutant, VonNeumannAlgebra.coe_mk,
    StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]

theorem compress_mem {X : H →L[ℂ] H} (hX : X ∈ M) :
    compressTo (space M Ω) X ∈ algebra M Ω :=
  (mem_iff M Ω).mpr (Set.subset_centralizer_centralizer
    (show compressTo (space M Ω) X ∈ (image M Ω : Set _) from ⟨X,hX,rfl⟩))

theorem compress_dual {Y : H →L[ℂ] H} (hY : Y ∈ M.commutant) :
    compressTo (space M Ω) Y ∈ (algebra M Ω).commutant := by
  rw [← SetLike.mem_coe, algebra, VonNeumannAlgebra.commutant_commutant,
    VonNeumannAlgebra.coe_mk, StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq,
    Set.union_self]
  rintro _ ⟨X,hX,rfl⟩
  obtain ⟨A,hA,ha⟩ := restrict_action M Ω hX
  obtain ⟨B,hB,hb⟩ := dual_action M Ω hY
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← (ha _).1, ← hb, ← hb, ← (ha _).1,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.mp hB A hA]

theorem approx_family {Y} (hy : Y ∈ algebra M Ω) {ι : Type} [Fintype ι]
    (x : ι → space M Ω) {ε : ℝ} (he : 0 < ε) :
    ∃ X ∈ M, ∀ i, dist (compressTo (space M Ω) X (x i)) (Y (x i)) < ε ∧
      dist (star (compressTo (space M Ω) X) (x i)) (star Y (x i)) < ε := by
  obtain ⟨_,⟨X,hX,rfl⟩,hx⟩ := Amplification.exists_close ((mem_iff M Ω).mp hy) x he
  exact ⟨X,hX,fun i => ⟨(dist_comm _ _).trans_lt (hx i).1, (dist_comm _ _).trans_lt (hx i).2⟩⟩

end Support

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain
end
