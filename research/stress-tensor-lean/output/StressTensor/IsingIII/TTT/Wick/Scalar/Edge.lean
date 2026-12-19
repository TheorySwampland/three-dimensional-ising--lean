module

public import StressTensor.IsingIII.TTT.Wick.Scalar.EdgePull
public import StressTensor.IsingIII.TTT.Wick.Scalar.Affine
public import StressTensor.IsingIII.TTT.Wick.Scalar.Kelvin

/-! Affine and inversion covariance of every scalar Wick edge with both derivative ports. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Matrix Filter QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open scoped Topology ContDiff

/-- An affine similarity scales the scalar edge by the inverse length ratio. -/
theorem line_affine {Q : Tensor} (hQ : Q.transpose * Q = 1) {r : ℝ} (hr : 0 < r)
    (v : Point 2) {x y : Point 2} (hxy : x ≠ y) :
    line (r • Q.mulVec x + v) (r • Q.mulVec y + v) =
      r⁻¹ • pull (affine Q r) (affine Q r) (line x y) := by
  let T := fun u : Point 2 => r • Q.mulVec u + v
  have hf (u : Point 2) : Carries T (fun _ => 1) (affine Q r) u := by
    intro f g hg he
    simp only [one_mul] at he
    rw [one_smul]
    exact atPoint_affine u hQ hr v hg he
  have he : ∀ᶠ u in 𝓝 x, ∀ᶠ w in 𝓝 y, scalarProp (T u) (T w) =
      r⁻¹ * 1 * 1 * scalarProp u w := by
    refine Eventually.of_forall fun u => Eventually.of_forall fun w => ?_
    dsimp only [T, scalarProp]
    rw [StressTensor.ThreePoint.similarity_radius hr hQ v u w]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  simpa only [mul_one, T] using line_map hxy (hf x) (hf y) r⁻¹ he

/-- Inversion gives one radius factor for each endpoint of the scalar edge. -/
theorem line_kelvin {x y : Point 2} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    line (Kelvin.inv x) (Kelvin.inv y) =
      (radius x * radius y) • pull (kelvin x) (kelvin y) (line x y) := by
  have hf (u : Point 2) (hu : u ≠ 0) : Carries Kelvin.inv radius (kelvin u) u :=
    fun _ _ hg he => atPoint_kelvin hu hg he
  have he : ∀ᶠ u in 𝓝 x, ∀ᶠ w in 𝓝 y, scalarProp (Kelvin.inv u) (Kelvin.inv w) =
      1 * radius u * radius w * scalarProp u w := by
    filter_upwards [eventually_ne_nhds hx] with u hu
    filter_upwards [eventually_ne_nhds hy] with w hw
    dsimp only [scalarProp, Kelvin.inv]
    rw [radius_sub_inversion hu hw]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  simpa only [one_mul] using line_map hxy (hf x hx) (hf y hy) 1 he

end StressTensor.IsingIII.TTT.Wick.Scalar
end
