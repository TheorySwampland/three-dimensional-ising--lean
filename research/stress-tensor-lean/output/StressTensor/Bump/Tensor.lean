module

public import StressTensor.Bump.Covariance
public import StressTensor.Mollifier.Basic
public import StressTensor.Template
public import UniqueCFT.Conformal.Radial.Ball
import UniqueCFT.Analysis.HarmonicProfile

/-! Constant-polarization windows for a stress insertion. Every test
is translated from the same radial kernel as the convolution formula. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling UniqueCFT.Radial
open scoped Pointwise

/-- This form is definitionally equal to the window with polarization H x. -/
def tensor (r : ℝ) (x : Point 2) (A : Tensor) (y : Point 2) : Tensor :=
  φ r (y - x) • A

theorem tensor_apply (r : ℝ) (x : Point 2) (A : Tensor) (y : Point 2) :
    tensor r x A y = centered r x y • A := by rw [tensor, centered_apply]

theorem tensor_zero (r : ℝ) (A : Tensor) (y : Point 2) :
    tensor r 0 A y = φ r y • A := by rw [tensor, sub_zero]

def tensorMap (r : ℝ) (x : Point 2) : Tensor →ₗ[ℝ] Point 2 → Tensor where
  toFun := tensor r x
  map_add' A B := funext fun _ => smul_add _ A B
  map_smul' c A := funext fun _ => smul_comm _ c A

theorem tensor_contract (r : ℝ) (x : Point 2) (A B : Tensor) (y : Point 2) :
    contract (tensor r x A y) B = φ r (y - x) * contract A B :=
  contract_smul_left _ _ _

variable {r s : ℝ} {A : Tensor} {H : Point 2 → Tensor}

theorem tensor_tsupport (hr : 0 < r) (x : Point 2) (A : Tensor) :
    tsupport (tensor r x A) ⊆ {y | radius (y - x) ≤ r / 2} := by
  refine Set.Subset.trans (closure_mono ?_) (centered_tsupport hr x)
  intro y hy
  exact fun he => hy (by rw [tensor_apply, he, zero_smul])

theorem tensor_insideAt (hr : 0 < r) (x : Point 2) (A : Tensor) :
    tsupport (tensor r x A) ⊆ insideAt x r :=
  fun _ hy => lt_of_le_of_lt (tensor_tsupport hr x A hy) (half_lt_self hr)

theorem tensor_inside (hr : 0 < r) (A : Tensor) :
    tsupport (fun y => φ r y • A) ⊆ inside r := by
  rw [← funext (tensor_zero r A)]
  simpa only [insideAt, inside, sub_zero] using tensor_insideAt hr 0 A

theorem tensor_closedBall (hr : 0 < r) (x : Point 2) (A : Tensor) :
    tsupport (tensor r x A) ⊆ Metric.closedBall x (r / 2) := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (UniqueCFT.norm_le_euclidean_radius _).trans (tensor_tsupport hr x A hy)

theorem tensor_test (hr : 0 < r) (x : Point 2) (hA : A.IsSymm) :
    IsTensorTest (tensor r x A) := by
  refine ⟨(isCompact_closedBall x (r / 2)).of_isClosed_subset
    (isClosed_tsupport _) (tensor_closedBall hr x A), fun _ => hA.smul _, ?_⟩
  exact fun _ _ => ((smooth r).comp (contDiff_id.sub contDiff_const)).mul contDiff_const

theorem tensor_test_zero (hr : 0 < r) (hA : A.IsSymm) :
    IsTensorTest (fun y => φ r y • A) := by
  rw [← funext (tensor_zero r A)]
  exact tensor_test hr 0 hA

theorem tensor_mass (hr : 0 < r) (x : Point 2) (A : Tensor) (i j : Fin 3) :
    (∫ y, tensor r x A y i j) = A i j := by
  simp only [tensor_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_mul_const, (centered_unit hr x).mass, one_mul]

theorem window_eq (r : ℝ) (H : Point 2 → Tensor) (x : Point 2) :
    Mollifier.window (φ r) H x = tensor r x (H x) := rfl

theorem window_test (hr : 0 < r) (hH : IsTensorTest H) (x : Point 2) :
    IsTensorTest (fun y => φ r (y - x) • H x) :=
  tensor_test hr x (hH.2.1 x)

theorem window_support (hr : 0 < r) (hH : HasCompactSupport H) (x : Point 2) :
    tsupport (fun y => φ r (y - x) • H x) ⊆ tsupport H + Metric.closedBall 0 (r / 2) :=
  Mollifier.window_support (unit_half hr) hH x

theorem tensor_motion (r : ℝ) (g : Rigid) (x y : Point 2) (A : Tensor) :
    tensor r (g.motion x) (transform g.Q A) (g.motion y) = transform g.Q (tensor r x A y) := by
  rw [tensor_apply, tensor_apply, motion, transform, transform, Matrix.mul_smul, Matrix.smul_mul]

theorem tensor_mirror (r : ℝ) (v x y : Point 2) (A : Tensor) :
    tensor r ((mirror v).motion x) (transform (UniqueCFT.Radial.householder v) A) y =
      transform (UniqueCFT.Radial.householder v) (tensor r x A ((mirror v).motion y)) := by
  have h := tensor_motion r (mirror v) x ((mirror v).motion y) A
  rw [mirror_twice] at h
  exact h

theorem tensor_scale (hs : 0 < s) (hr : 0 < r) (x y : Point 2) (A : Tensor) :
    tensor (s * r) (s • x) A y = s⁻¹ ^ 3 • tensor r x A (s⁻¹ • y) := by
  rw [tensor, tensor, scale_mul hs hr, smul_sub, inv_smul_smul₀ hs.ne', mul_smul]

theorem tensor_scale_one (hr : 0 < r) (A : Tensor) (y : Point 2) :
    φ r y • A = (r ^ 3)⁻¹ • (φ 1 (r⁻¹ • y) • A) := by
  rw [scale hr, mul_smul, inv_pow]

end StressTensor.Bump
end
