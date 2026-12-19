module

public import StressTensor.IsingIII.EvenPair.Tensor.Main

/-! A rank-one leg can be contracted first. The resulting coefficients
depend only on the input functional and the joint record. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Tensor

open Filter Set MeasureTheory UniqueCFT UniqueCFT.Coupling UniqueCFT.Radial
open UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {μ : FieldLaw} {U V U' V' : Set (Point 2)} {C D : ℝ}

namespace Comparison

variable (h : Comparison μ U V C) (k : Comparison μ U' V' D)

#check @ContinuousLinearMap.smulRight_apply
#check @LinearMap.mkContinuous

/-- Both outputs have fixed directions. -/
theorem act_smulRight (f : localSpace μ U →L[ℝ] ℝ) (g : localSpace μ V →L[ℝ] ℝ)
    (x : localSpace μ U') (y : localSpace μ V') :
    h.act k (f.smulRight x) (g.smulRight y) = (h.scalar f g).smulRight (k.pair x y) := by
  apply h.ext
  intro a b
  rw [act_pair, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, scalar_pair, pair_smul_left, pair_smul_right, mul_smul]

/-- Contract the left functional before the right operator acts. -/
theorem act_smulRight_left (f : localSpace μ U →L[ℝ] ℝ)
    (B : localSpace μ V →L[ℝ] localSpace μ V') (x : localSpace μ U')
    (w : localSpace μ (U ∪ V)) :
    h.act k (f.smulRight x) B w = k.pair x (B (h.rightSlice f w)) := by
  let X : localSpace μ V' →L[ℝ] localSpace μ (U' ∪ V') :=
    (k.bilinear x).mkContinuous (Real.sqrt D * ‖x‖) fun y =>
      (k.pair_norm_le x y).trans_eq (mul_assoc _ _ _).symm
  have he : h.act k (f.smulRight x) B = X.comp (B.comp (h.rightSlice f)) := by
    apply h.ext
    intro a b
    rw [act_pair, ContinuousLinearMap.smulRight_apply, pair_smul_left,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rightSlice_pair,
      map_smul, map_smul]
    rfl
  exact DFunLike.congr_fun he w

/-- Contract the right functional before the left operator acts. -/
theorem act_smulRight_right (A : localSpace μ U →L[ℝ] localSpace μ U')
    (g : localSpace μ V →L[ℝ] ℝ) (y : localSpace μ V')
    (w : localSpace μ (U ∪ V)) :
    h.act k A (g.smulRight y) w = k.pair (A (h.leftSlice g w)) y := by
  let Y : localSpace μ U' →L[ℝ] localSpace μ (U' ∪ V') :=
    (k.bilinear.flip y).mkContinuous (Real.sqrt D * ‖y‖) fun x =>
      (k.pair_norm_le x y).trans_eq (by rw [mul_comm ‖x‖, mul_assoc])
  have he : h.act k A (g.smulRight y) = Y.comp (A.comp (h.leftSlice g)) := by
    apply h.ext
    intro a b
    rw [act_pair, ContinuousLinearMap.smulRight_apply, pair_smul_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, leftSlice_pair,
      map_smul, map_smul]
    rfl
  exact DFunLike.congr_fun he w

end Comparison

#check @Comparison.act_smulRight
#print axioms Comparison.act_smulRight
#check @Comparison.act_smulRight_left
#print axioms Comparison.act_smulRight_left
#check @Comparison.act_smulRight_right
#print axioms Comparison.act_smulRight_right

end StressTensor.IsingIII.EvenPair.Tensor
end
