module

public import UniqueCFT.Entropy.Planar.Basis.Definition
public import UniqueCFT.Entropy.Planar.Matrix.Bounded

/-! Elementary projection and Bessel identities for finite columns
sharing the same initial projection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Basis

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : Op H} {S : VonNeumannAlgebra H} {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v : ι → Op H}

theorem norm_sq_star (x : Op H) (y : H) :
    ‖x y‖ ^ 2 = RCLike.re ⟪y, (star x * x) y⟫_ℂ := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]

theorem star_eq_right {x y : Op H} (h : x = y) : star x = star y :=
  congrArg star h

theorem supported_star (hQ : IsStarProjection Q) {x : Op H} (h : x * Q = x) :
    Q * star x = star x := by
  simpa only [star_mul, hQ.isSelfAdjoint.star_eq] using star_eq_right h

theorem star_zero_of_mul {x y : Op H} (h : x * y = 0) : star y * star x = 0 := by
  simpa only [star_mul, star_zero] using star_eq_right h

namespace Columns

variable (h : Columns Q S s v)
include h

theorem self (i : ι) (hi : i ∈ s) : star (v i) * v i = Q := by
  rw [h.pair i hi i hi, ite_eq_left rfl]

theorem block_mem : block s v ∈ S :=
  sum_mem fun i hi => mul_mem (h.mem i hi) (star_mem (h.mem i hi))

theorem block_mul {i : ι} (hi : i ∈ s) : block s v * v i = v i := by
  rw [block, Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
  · rw [mul_assoc, h.self i hi, h.support i hi]
  · intro j hj hji
    rw [mul_assoc, h.pair j hj i hi, ite_eq_right hji, mul_zero]

theorem block_projection : IsStarProjection (block s v) := by
  refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
  · change block s v * (∑ i ∈ s, v i * star (v i)) = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, h.block_mul hi]
  · simp only [block, star_sum, star_mul, star_star]

theorem star_mul_block {i : ι} (hi : i ∈ s) : star (v i) * block s v = star (v i) := by
  simpa only [star_mul, h.block_projection.isSelfAdjoint.star_eq] using star_eq_right (h.block_mul hi)

theorem norm_sq (x : H) (hx : Q x = x) (i : ι) (hi : i ∈ s) :
    ‖v i x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_star, h.self i hi, hx, inner_self_eq_norm_sq]

theorem block_energy (x : H) :
    ∑ i ∈ s, ‖star (v i) x‖ ^ 2 = ‖block s v x‖ ^ 2 := by
  rw [norm_sq_star (block s v), h.block_projection.isSelfAdjoint.star_eq,
    h.block_projection.isIdempotentElem.eq]
  simp only [norm_sq_star (star _), star_star, block, sum_apply, inner_sum, map_sum]

theorem bessel (x : H) : ∑ i ∈ s, ‖star (v i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [h.block_energy]
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [one_mul] using (block s v).le_of_opNorm_le h.block_projection.norm_le x) _

end Columns
end UniqueCFT.Entropy.Planar.Basis
end
