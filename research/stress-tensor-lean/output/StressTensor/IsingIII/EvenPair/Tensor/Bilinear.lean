module

public import StressTensor.IsingIII.EvenPair.Tensor.Action

/-! Linearity, composition and perturbation bounds for the tensor action.
Each identity is first checked on products and then extended by density. -/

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
    (A : localSpace μ U →L[ℝ] localSpace μ U')
    (B : localSpace μ V →L[ℝ] localSpace μ V')
    (A' : localSpace μ U →L[ℝ] localSpace μ U')
    (B' : localSpace μ V →L[ℝ] localSpace μ V')

theorem act_add_left : h.act k (A+A') B = h.act k A B + h.act k A' B := by
  apply h.ext
  intro f g
  rw [add_apply, act_pair, act_pair, act_pair,
    add_apply, pair_add_left]

theorem act_add_right : h.act k A (B+B') = h.act k A B + h.act k A B' := by
  apply h.ext
  intro f g
  rw [add_apply, act_pair, act_pair, act_pair,
    add_apply, pair_add_right]

theorem act_smul_left (c : ℝ) : h.act k (c • A) B = c • h.act k A B := by
  apply h.ext
  intro f g
  rw [smul_apply, act_pair, act_pair, smul_apply,
    pair_smul_left]

theorem act_smul_right (c : ℝ) : h.act k A (c • B) = c • h.act k A B := by
  apply h.ext
  intro f g
  rw [smul_apply, act_pair, act_pair, smul_apply,
    pair_smul_right]

def actLinear : (localSpace μ U →L[ℝ] localSpace μ U') →ₗ[ℝ]
    (localSpace μ V →L[ℝ] localSpace μ V') →ₗ[ℝ]
    (localSpace μ (U ∪ V) →L[ℝ] localSpace μ (U' ∪ V')) where
  toFun A := { toFun := h.act k A
               map_add' := h.act_add_right k A
               map_smul' := fun c B => h.act_smul_right k A B c }
  map_add' A A' := LinearMap.ext fun B => h.act_add_left k A B A'
  map_smul' c A := LinearMap.ext fun B => h.act_smul_left k A B c

theorem act_sub_left : h.act k (A-A') B = h.act k A B - h.act k A' B :=
  map_sub ((h.actLinear k).flip B) A A'

theorem act_sub_right : h.act k A (B-B') = h.act k A B - h.act k A B' :=
  map_sub (h.actLinear k A) B B'

theorem act_sum_left {ι : Type*} (s : Finset ι) (T : ι → localSpace μ U →L[ℝ] localSpace μ U') :
    h.act k (∑ i ∈ s, T i) B = ∑ i ∈ s, h.act k (T i) B :=
  map_sum ((h.actLinear k).flip B) T s

theorem act_sum_right {ι : Type*} (s : Finset ι) (T : ι → localSpace μ V →L[ℝ] localSpace μ V') :
    h.act k A (∑ i ∈ s, T i) = ∑ i ∈ s, h.act k A (T i) :=
  map_sum (h.actLinear k A) T s

theorem act_comp {W Z : Set (Point 2)} {L : ℝ} (l : Comparison μ W Z L)
    (X : localSpace μ U' →L[ℝ] localSpace μ W)
    (Y : localSpace μ V' →L[ℝ] localSpace μ Z) :
    (k.act l X Y).comp (h.act k A B) = h.act l (X.comp A) (Y.comp B) := by
  apply h.ext
  intro f g
  rw [ContinuousLinearMap.comp_apply, act_pair, act_pair, act_pair]
  rfl

theorem act_id :
    h.act h (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _) =
      ContinuousLinearMap.id ℝ _ := by
  apply h.ext
  intro f g
  rw [act_pair]
  rfl

/-- A simultaneous perturbation estimate with one comparison constant
for the input and one for the output. -/
theorem act_sub_bound : ‖h.act k A B - h.act k A' B'‖ ≤
    Real.sqrt D * Real.sqrt C * (‖A-A'‖ * ‖B‖ + ‖A'‖ * ‖B-B'‖) := by
  have he : h.act k A B - h.act k A' B' =
      h.act k (A-A') B + h.act k A' (B-B') := by
    rw [act_sub_left, act_sub_right]
    exact (sub_add_sub_cancel (h.act k A B) (h.act k A' B) (h.act k A' B')).symm
  rw [he, mul_add]
  exact (norm_add_le (h.act k (A-A') B) (h.act k A' (B-B'))).trans
    (add_le_add (h.act_norm k (A-A') B) (h.act_norm k A' (B-B')))

theorem act_sub_apply_le (w : localSpace μ (U ∪ V)) :
    ‖h.act k A B w - h.act k A' B' w‖ ≤
      Real.sqrt D * Real.sqrt C * (‖A-A'‖ * ‖B‖ + ‖A'‖ * ‖B-B'‖) * ‖w‖ :=
  (h.act k A B - h.act k A' B').le_of_opNorm_le (h.act_sub_bound k A B A' B') w

end Comparison

#check @Comparison.act_add_left
#print axioms Comparison.act_add_left
#check @Comparison.act_add_right
#print axioms Comparison.act_add_right
#check @Comparison.act_smul_left
#print axioms Comparison.act_smul_left
#check @Comparison.act_smul_right
#print axioms Comparison.act_smul_right
#check @Comparison.actLinear
#print axioms Comparison.actLinear
#check @Comparison.act_sub_left
#print axioms Comparison.act_sub_left
#check @Comparison.act_sub_right
#print axioms Comparison.act_sub_right
#check @Comparison.act_sum_left
#print axioms Comparison.act_sum_left
#check @Comparison.act_sum_right
#print axioms Comparison.act_sum_right
#check @Comparison.act_comp
#print axioms Comparison.act_comp
#check @Comparison.act_id
#print axioms Comparison.act_id
#check @Comparison.act_sub_bound
#print axioms Comparison.act_sub_bound
#check @Comparison.act_sub_apply_le
#print axioms Comparison.act_sub_apply_le

end StressTensor.IsingIII.EvenPair.Tensor
end
