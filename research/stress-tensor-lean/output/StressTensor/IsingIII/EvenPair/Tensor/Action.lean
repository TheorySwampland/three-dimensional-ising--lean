module

public import StressTensor.IsingIII.EvenPair.Tensor.Embed

/-! Real linear maps act separately on two restricted records. Their
operator on the full joint record is the unique continuous extension
from elementary products. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Tensor

open Filter Set MeasureTheory UniqueCFT UniqueCFT.Coupling UniqueCFT.Radial
open UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {μ : FieldLaw} {U V U' V' : Set (Point 2)} {C D : ℝ}

open scoped TensorProduct

namespace Comparison

variable (h : Comparison μ U V C) (k : Comparison μ U' V' D)
    (A : localSpace μ U →L[ℝ] localSpace μ U')
    (B : localSpace μ V →L[ℝ] localSpace μ V')

/-- Act on both factors, retaining the joint law on each side. -/
def act : localSpace μ (U ∪ V) →L[ℝ] localSpace μ (U' ∪ V') :=
  letI : CompleteSpace (localSpace μ (U' ∪ V')) := (closed_localSpace μ _).completeSpace_coe
  (k.embed.comp (TensorProduct.mapL A B).toLinearMap).extendOfNorm h.embed

private theorem map_bound (x : localSpace μ U ⊗[ℝ] localSpace μ V) :
    ‖k.embed.comp (TensorProduct.mapL A B).toLinearMap x‖ ≤
      Real.sqrt D * Real.sqrt C * (‖A‖ * ‖B‖) * ‖h.embed x‖ := by
  have he := (TensorProduct.mapL A B).le_of_opNorm_le (TensorProduct.norm_mapL_le A B) x
  refine (k.embed_bound (TensorProduct.mapL A B x)).1.trans ?_
  refine (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.embed_bound x).2
    (mul_nonneg (norm_nonneg A) (norm_nonneg B))) (Real.sqrt_nonneg _)).trans_eq ?_
  ac_rfl

theorem act_embed (x : localSpace μ U ⊗[ℝ] localSpace μ V) :
    h.act k A B (h.embed x) = k.embed (TensorProduct.mapL A B x) := by
  let : CompleteSpace (localSpace μ (U' ∪ V')) := (closed_localSpace μ _).completeSpace_coe
  exact LinearMap.extendOfNorm_eq h.embed_dense ⟨_, h.map_bound k A B⟩ x

theorem act_pair (f : localSpace μ U) (g : localSpace μ V) :
    h.act k A B (h.pair f g) = k.pair (A f) (B g) :=
  h.act_embed k A B (f ⊗ₜ[ℝ] g)

theorem act_norm :
    ‖h.act k A B‖ ≤ Real.sqrt D * Real.sqrt C * (‖A‖ * ‖B‖) := by
  let : CompleteSpace (localSpace μ (U' ∪ V')) := (closed_localSpace μ _).completeSpace_coe
  exact LinearMap.opNorm_extendOfNorm_le h.embed_dense (by positivity) (h.map_bound k A B)

theorem act_apply_le (w : localSpace μ (U ∪ V)) :
    ‖h.act k A B w‖ ≤ Real.sqrt D * Real.sqrt C * (‖A‖ * ‖B‖) * ‖w‖ :=
  (h.act k A B).le_of_opNorm_le (h.act_norm k A B) w

/-- The bound is uniform in the number of summands and allows
cancellation before either norm is taken. -/
theorem sum_pair_bound {ι : Type*} (s : Finset ι)
    (f : ι → localSpace μ U) (g : ι → localSpace μ V) :
    ‖∑ i ∈ s, k.pair (A (f i)) (B (g i))‖ ≤
      Real.sqrt D * Real.sqrt C * (‖A‖ * ‖B‖) * ‖∑ i ∈ s, h.pair (f i) (g i)‖ := by
  simpa only [map_sum, act_pair] using h.act_apply_le k A B (∑ i ∈ s, h.pair (f i) (g i))

end Comparison

#check @Comparison.act
#print axioms Comparison.act
#check @Comparison.act_embed
#print axioms Comparison.act_embed
#check @Comparison.act_pair
#print axioms Comparison.act_pair
#check @Comparison.act_norm
#print axioms Comparison.act_norm
#check @Comparison.act_apply_le
#print axioms Comparison.act_apply_le
#check @Comparison.sum_pair_bound
#print axioms Comparison.sum_pair_bound

end StressTensor.IsingIII.EvenPair.Tensor
end
