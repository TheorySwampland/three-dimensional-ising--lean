module

public import StressTensor.Affine.Edge.Noise
public import StressTensor.Local.Precision
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The two orthogonal coordinate spaces of a block observation. Both
components are identified in ambient coordinates, including empty cells.
The low-dimensional Gaussian estimate transfers through the first marginal. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Amplified

open MeasureTheory ProbabilityTheory QFTModel.Ising3D UniqueCFT.Observation
open StressTensor.Affine.Translation (block block_orthogonal)
open scoped RealInnerProductSpace

variable {D : Finset Site} {κ : Type} [DecidableEq κ] (π : ↥D → κ)

abbrev low := LinearMap.range (block π)

abbrev lowSplit := (low π).orthogonalDecomposition

theorem starProjection_low (x : Space D) : (low π).starProjection x = block π x := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ⟨x, rfl⟩ ?_
  rintro _ ⟨y, rfl⟩
  exact block_orthogonal π y x

theorem retained_val (x : Space D) :
    (Local.retained (lowSplit π) x).val = block π x := by
  change (((low π).orthogonalDecomposition x).fst : Space D) = _
  rw [Submodule.fst_orthogonalDecomposition_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, starProjection_low]

theorem split_snd_val (x : Space D) :
    ((Gaussian.split (lowSplit π) x).2 : Space D) = x - block π x := by
  change (((low π).orthogonalDecomposition x).snd : Space D) = _
  rw [Submodule.snd_orthogonalDecomposition_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    starProjection_low]

theorem retained_inner (x y : Space D) :
    ⟪Local.retained (lowSplit π) x, Local.retained (lowSplit π) y⟫ =
      ⟪block π x, block π y⟫ := by
  rw [← retained_val π x, ← retained_val π y]
  rfl

theorem split_snd_inner (x y : Space D) :
    ⟪(Gaussian.split (lowSplit π) x).2, (Gaussian.split (lowSplit π) y).2⟫ =
      ⟪x - block π x, y - block π y⟫ := by
  rw [← split_snd_val π x, ← split_snd_val π y]
  rfl

theorem retained_norm (x : Space D) :
    ‖Local.retained (lowSplit π) x‖ = ‖block π x‖ := by
  rw [← retained_val π x]
  rfl

theorem split_snd_norm (x : Space D) :
    ‖(Gaussian.split (lowSplit π) x).2‖ = ‖x - block π x‖ := by
  rw [← split_snd_val π x]
  rfl

theorem noise_square [Fintype κ] (K : ℝ) (hk : 4 * (Fintype.card κ : ℝ) ≤ K) :
    Integrable (fun w => Real.exp (‖w‖ ^ 2 / K)) (stdGaussian (low π)) ∧
    (∫ w, Real.exp (‖w‖ ^ 2 / K) ∂stdGaussian (low π)) ≤ Real.sqrt 2 := by
  have h : MeasurePreserving (Local.retained (lowSplit π)) (stdGaussian (Space D))
      (stdGaussian (low π)) := Gaussian.measurePreserving_split_fst (lowSplit π)
  have hm : Measurable (fun w : low π => Real.exp (‖w‖ ^ 2 / K)) :=
    ((measurable_norm.pow_const 2).div_const K).exp
  obtain ⟨hi, hb⟩ := Edge.noise_square π K hk
  refine ⟨(h.integrable_comp hm.aestronglyMeasurable).mp ?_, ?_⟩
  · simpa only [Function.comp_def, retained_norm] using hi
  rw [← h.map_eq, integral_map h.aemeasurable hm.aestronglyMeasurable]
  simpa only [retained_norm] using hb

end StressTensor.Affine.Amplified
end
