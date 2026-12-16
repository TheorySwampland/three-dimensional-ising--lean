module

public import UniqueCFT.Conformal.Spectrum.Covariance
public import UniqueCFT.Field.Spectrum.Gram
import Mathlib.Tactic.Positivity

/-! Physical null rotations in dimension 2+1. The parameters are
normalized by the coordinates q = z − t and v = z + t. Wightman
invariance supplies genuine unitary operators on the vacuum space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano.NullRotation

open Matrix QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D UniqueCFT.Geometry GNS.Spectrum

def matrix (b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + b^2 / 2, -(b^2 / 2), b;
    b^2 / 2, 1 - b^2 / 2, b;
    b, -b, 1]

theorem adjoint (b : ℝ) : metricAdjoint (matrix b) = matrix (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [metricAdjoint, metric, matrix, mul_apply, Fin.sum_univ_succ]

theorem inverse (b : ℝ) : matrix (-b) * matrix b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matrix, mul_apply, Fin.sum_univ_succ] <;> ring

theorem proper (b : ℝ) : IsProperOrthochronous (matrix b) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hm : metric ℝ 2 * metric ℝ 2 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [metric, mul_apply, Fin.sum_univ_succ]
    have h := congrArg (metric ℝ 2 * ·) (inverse b)
    rw [← adjoint, metricAdjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hm, one_mul, mul_one] at h
    exact h
  · simp [matrix, det_fin_three]
    ring
  · change 1 ≤ 1 + b ^ 2 / 2
    exact le_add_of_nonneg_right (by positivity)

def rotation (b : ℝ) : Point 2 ≃L[ℝ] Point 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { (matrix b).toLin' with
      invFun := (matrix (-b)).toLin'
      left_inv := fun x => by
        change matrix (-b) *ᵥ (matrix b *ᵥ x) = x
        rw [mulVec_mulVec, inverse, one_mulVec]
      right_inv := fun x => by
        change matrix b *ᵥ (matrix (-b) *ᵥ x) = x
        rw [mulVec_mulVec, show matrix b * matrix (-b) = 1 by
          simpa only [neg_neg] using inverse (-b), one_mulVec] }

theorem coordinates (b : ℝ) (x : Point 2) :
    Diamond.nullFrame (rotation b x) = Wedge.nullMove 0 b 0 (Diamond.nullFrame x) := by
  change Diamond.nullFrame (matrix b *ᵥ x) = _
  ext <;> simp [Diamond.nullFrame, Wedge.ofSpaceTime, Wedge.nullMove, matrix,
    dotProduct, Fin.sum_univ_succ] <;> ring

def letter (b : ℝ) : RealTest ≃ RealTest where
  toFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (rotation b).symm
  invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (rotation b)
  left_inv := fun f => by
    apply SchwartzMap.ext
    intro x
    change f ((rotation b).symm (rotation b x)) = f x
    rw [ContinuousLinearEquiv.symm_apply_apply]
  right_inv := fun f => by
    apply SchwartzMap.ext
    intro x
    change f (rotation b ((rotation b).symm x)) = f x
    rw [ContinuousLinearEquiv.apply_symm_apply]

theorem letter_apply (b : ℝ) (f : RealTest) (x : Point 2) :
    letter b f x = f (metricAdjoint (matrix b) *ᵥ x) := by
  rw [adjoint]
  rfl

variable (R : WightmanFamily 2)

theorem preserves (b : ℝ) : (GNS.family R).Preserves (letter b) := by
  intro u
  let g : Test 2 u.length := SchwartzMap.productTensor fun i =>
    SchwartzMap.postcompCLM Complex.ofRealCLM (letter b (u.get i))
  have hg (x : Config 2 u.length) : g x = ∏ i, (letter b (u.get i) (x i) : ℂ) := by
    unfold g
    rw [SchwartzMap.productTensor_apply]
    rfl
  change GNS.moment R.W (u.map (letter b)) = GNS.moment R.W u
  rw [GNS.moment_map _ u _ g hg, GNS.moment]
  symm
  apply R.axioms.invariant.2 _ (matrix b) (proper b)
  intro x
  simp only [hg, GNS.tensor_apply, letter_apply]

def unitary (b : ℝ) : Wedge.Motion (GNS.space R) :=
  LinearIsometryEquiv.ofSurjective (preserves R b).action
    ((Wick.total_words R).surjective _ fun u => by
      refine ⟨GNS.vector R (u.map (letter b).symm), ?_⟩
      change (preserves R b).action ((GNS.family R).vector _) = _
      rw [(preserves R b).action_vector, List.map_map]
      simp [GNS.vector])

theorem relabel (b : ℝ) : Edge.Relabel R (unitary R b) (letter b) :=
  (preserves R b).action_vector

end UniqueCFT.Modular.Bisognano.NullRotation
end
