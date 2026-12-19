module

public import StressTensor.IsingIII.EvenPair.Tensor.Bilinear

/-! Scalar and vector-valued contraction of a joint local reading.
The scalar leg is contracted before applying the vector-valued map.
Thus the output space need only be a real normed space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Tensor

open Filter Set MeasureTheory UniqueCFT UniqueCFT.Coupling UniqueCFT.Radial
open UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {μ : FieldLaw} {U V U' V' : Set (Point 2)} {C D : ℝ}

open scoped TensorProduct

#check @TensorProduct.rid
#check @TensorProduct.lid
#check @TensorProduct.norm_rid
#check @TensorProduct.norm_lid
#check @ContinuousLinearMap.norm_lTensor_le
#check @ContinuousLinearMap.norm_rTensor_le

namespace Comparison

variable (h : Comparison μ U V C)

section

variable (g : localSpace μ V →L[ℝ] ℝ)

def onLeft : localSpace μ U ⊗[ℝ] localSpace μ V →ₗ[ℝ] localSpace μ U :=
  (TensorProduct.rid ℝ (localSpace μ U)).toLinearMap.comp
    (g.lTensor (localSpace μ U)).toLinearMap

include h in
private theorem onLeft_bound (x : localSpace μ U ⊗[ℝ] localSpace μ V) :
    ‖onLeft g x‖ ≤ Real.sqrt C * ‖g‖ * ‖h.embed x‖ := by
  change ‖TensorProduct.rid ℝ (localSpace μ U) (g.lTensor _ x)‖ ≤ _
  rw [TensorProduct.norm_rid]
  refine ((g.lTensor _).le_of_opNorm_le (g.norm_lTensor_le _) x).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.embed_bound x).2 (norm_nonneg g)).trans_eq (by ac_rfl)

/-- Contract the right input with a scalar functional. -/
def leftSlice : localSpace μ (U ∪ V) →L[ℝ] localSpace μ U :=
  letI : CompleteSpace (localSpace μ U) := (closed_localSpace μ _).completeSpace_coe
  LinearMap.extendOfNorm (E := localSpace μ U ⊗[ℝ] localSpace μ V)
    (onLeft (U := U) g) h.embed

theorem leftSlice_pair (x : localSpace μ U) (y : localSpace μ V) :
    h.leftSlice g (h.pair x y) = g y • x := by
  let : CompleteSpace (localSpace μ U) := (closed_localSpace μ _).completeSpace_coe
  exact LinearMap.extendOfNorm_eq (E := localSpace μ U ⊗[ℝ] localSpace μ V)
    h.embed_dense ⟨_, h.onLeft_bound g⟩ (x ⊗ₜ[ℝ] y)

theorem leftSlice_norm : ‖h.leftSlice g‖ ≤ Real.sqrt C * ‖g‖ := by
  let : CompleteSpace (localSpace μ U) := (closed_localSpace μ _).completeSpace_coe
  exact LinearMap.opNorm_extendOfNorm_le (E := localSpace μ U ⊗[ℝ] localSpace μ V)
    h.embed_dense (by positivity) (h.onLeft_bound g)

end

section

variable (f : localSpace μ U →L[ℝ] ℝ)

def onRight : localSpace μ U ⊗[ℝ] localSpace μ V →ₗ[ℝ] localSpace μ V :=
  (TensorProduct.lid ℝ (localSpace μ V)).toLinearMap.comp
    (f.rTensor (localSpace μ V)).toLinearMap

include h in
private theorem onRight_bound (x : localSpace μ U ⊗[ℝ] localSpace μ V) :
    ‖onRight f x‖ ≤ Real.sqrt C * ‖f‖ * ‖h.embed x‖ := by
  change ‖TensorProduct.lid ℝ (localSpace μ V) (f.rTensor _ x)‖ ≤ _
  rw [TensorProduct.norm_lid]
  refine ((f.rTensor _).le_of_opNorm_le (f.norm_rTensor_le _) x).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.embed_bound x).2 (norm_nonneg f)).trans_eq (by ac_rfl)

/-- Contract the left input with a scalar functional. -/
def rightSlice : localSpace μ (U ∪ V) →L[ℝ] localSpace μ V :=
  letI : CompleteSpace (localSpace μ V) := (closed_localSpace μ _).completeSpace_coe
  LinearMap.extendOfNorm (E := localSpace μ U ⊗[ℝ] localSpace μ V)
    (onRight (V := V) f) h.embed

theorem rightSlice_pair (x : localSpace μ U) (y : localSpace μ V) :
    h.rightSlice f (h.pair x y) = f x • y := by
  let : CompleteSpace (localSpace μ V) := (closed_localSpace μ _).completeSpace_coe
  exact LinearMap.extendOfNorm_eq (E := localSpace μ U ⊗[ℝ] localSpace μ V)
    h.embed_dense ⟨_, h.onRight_bound f⟩ (x ⊗ₜ[ℝ] y)

theorem rightSlice_norm : ‖h.rightSlice f‖ ≤ Real.sqrt C * ‖f‖ := by
  let : CompleteSpace (localSpace μ V) := (closed_localSpace μ _).completeSpace_coe
  exact LinearMap.opNorm_extendOfNorm_le (E := localSpace μ U ⊗[ℝ] localSpace μ V)
    h.embed_dense (by positivity) (h.onRight_bound f)

end

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

section

variable (f : localSpace μ U →L[ℝ] K) (g : localSpace μ V →L[ℝ] ℝ)

def left : localSpace μ (U ∪ V) →L[ℝ] K := f.comp (h.leftSlice g)

theorem left_pair (x : localSpace μ U) (y : localSpace μ V) :
    h.left f g (h.pair x y) = g y • f x := by
  rw [left, ContinuousLinearMap.comp_apply, leftSlice_pair, map_smul]

theorem left_norm : ‖h.left f g‖ ≤ Real.sqrt C * (‖f‖ * ‖g‖) := by
  refine (f.opNorm_comp_le (h.leftSlice g)).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.leftSlice_norm g) (norm_nonneg f)).trans_eq (by ac_rfl)

end

section

variable (f : localSpace μ U →L[ℝ] ℝ) (g : localSpace μ V →L[ℝ] K)

def right : localSpace μ (U ∪ V) →L[ℝ] K := g.comp (h.rightSlice f)

theorem right_pair (x : localSpace μ U) (y : localSpace μ V) :
    h.right f g (h.pair x y) = f x • g y := by
  rw [right, ContinuousLinearMap.comp_apply, rightSlice_pair, map_smul]

theorem right_norm : ‖h.right f g‖ ≤ Real.sqrt C * (‖f‖ * ‖g‖) := by
  refine (g.opNorm_comp_le (h.rightSlice f)).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.rightSlice_norm f) (norm_nonneg g)).trans_eq (by ac_rfl)

end

variable (f : localSpace μ U →L[ℝ] ℝ) (g : localSpace μ V →L[ℝ] ℝ)

def scalar : localSpace μ (U ∪ V) →L[ℝ] ℝ := h.right f g

theorem scalar_pair (x : localSpace μ U) (y : localSpace μ V) :
    h.scalar f g (h.pair x y) = f x * g y := h.right_pair f g x y

theorem scalar_norm : ‖h.scalar f g‖ ≤ Real.sqrt C * (‖f‖ * ‖g‖) :=
  h.right_norm f g

end Comparison

#check @Comparison.onLeft
#print axioms Comparison.onLeft
#check @Comparison.onRight
#print axioms Comparison.onRight
#check @Comparison.leftSlice
#print axioms Comparison.leftSlice
#check @Comparison.leftSlice_pair
#print axioms Comparison.leftSlice_pair
#check @Comparison.leftSlice_norm
#print axioms Comparison.leftSlice_norm
#check @Comparison.rightSlice
#print axioms Comparison.rightSlice
#check @Comparison.rightSlice_pair
#print axioms Comparison.rightSlice_pair
#check @Comparison.rightSlice_norm
#print axioms Comparison.rightSlice_norm
#check @Comparison.left
#print axioms Comparison.left
#check @Comparison.left_pair
#print axioms Comparison.left_pair
#check @Comparison.left_norm
#print axioms Comparison.left_norm
#check @Comparison.right
#print axioms Comparison.right
#check @Comparison.right_pair
#print axioms Comparison.right_pair
#check @Comparison.right_norm
#print axioms Comparison.right_norm
#check @Comparison.scalar
#print axioms Comparison.scalar
#check @Comparison.scalar_pair
#print axioms Comparison.scalar_pair
#check @Comparison.scalar_norm
#print axioms Comparison.scalar_norm

end StressTensor.IsingIII.EvenPair.Tensor
end
