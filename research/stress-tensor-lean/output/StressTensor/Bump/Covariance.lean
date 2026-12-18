module

public import StressTensor.Bump.Main
public import UniqueCFT.Conformal.Diamond.Profile
public import NonzeroQFT.HankelPacket

/-! Exact covariance of the centered tests and their action on vector
readings, including translated centers and non-axis-aligned mirrors. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe)
open UniqueCFT.Coupling UniqueCFT.Diamond UniqueCFT.Radial

theorem centered_eq_shift (r : ℝ) (x : Point 2) : centered r x = shiftProbe x (φ r) :=
  SchwartzMap.ext fun y => centered_apply r x y

theorem shift_centered (r : ℝ) (t x : Point 2) :
    shiftProbe t (centered r x) = centered r (x + t) := by
  ext y
  change centered r x (y - t) = _
  rw [centered_apply, centered_apply, sub_sub, add_comm t x]

theorem motion (r : ℝ) (g : Rigid) (x y : Point 2) :
    centered r (g.motion x) (g.motion y) = centered r x y := by
  rw [centered_apply, centered_apply, g.motion_apply, g.motion_apply,
    add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, rotate r g.orthogonal]

theorem pull (r : ℝ) (g : Rigid) (x : Point 2) :
    g.pull (centered r x) = centered r (g.motion.symm x) := by
  ext y
  rw [Rigid.pull_apply, ← motion r g (g.motion.symm x) y, Homeomorph.apply_symm_apply]

theorem push (r : ℝ) (g : Rigid) (x : Point 2) :
    g.push (centered r x) = centered r (g.motion x) := by
  rw [← g.push_pull (centered r (g.motion x)), pull, Homeomorph.symm_apply_apply]

theorem mirror_centered (r : ℝ) (v x : Point 2) :
    (mirror v).pull (centered r x) = centered r ((mirror v).motion x) := by
  rw [pull]
  congr 1
  exact (mirror v).motion.injective (by rw [Homeomorph.apply_symm_apply, mirror_twice])

theorem mirror_φ (r : ℝ) (v : Point 2) : (mirror v).pull (φ r) = φ r := by
  rw [φ, mirror_centered, mirror_zero]

variable {s r : ℝ}

theorem dilate (hs : 0 < s) (hr : 0 < r) (x : Point 2) :
    pushScale s (centered r x) = centered (s * r) (s • x) := by
  ext y
  rw [pushScale_apply hs, centered_apply, centered_apply, scale_mul hs hr,
    smul_sub, inv_smul_smul₀ hs.ne', inv_pow]

theorem dilate_φ (hr : 0 < r) : pushScale r (φ 1) = φ r := by
  simpa only [φ, smul_zero, mul_one] using dilate hr zero_lt_one 0

theorem similarity (hs : 0 < s) (hr : 0 < r) (g : Rigid) (x y : Point 2) :
    centered (s * r) (g.motion (s • x)) (g.motion (s • y)) =
      s⁻¹ ^ 3 * centered r x y := by
  rw [motion, ← dilate hs hr, pushScale_apply hs, inv_smul_smul₀ hs.ne', inv_pow]

theorem integral_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : 0 < r) (x : Point 2) (F : Point 2 → E) :
    (∫ y, centered r x y • F y) = ∫ z, φ 1 z • F (r • z + x) := by
  rw [← integral_pushScale hr (φ 1) (fun z => F (z + x)), dilate_φ hr,
    ← integral_add_right_eq_self (fun y => centered r x y • F y) x]
  simp only [centered_apply, add_sub_cancel_right]

/-- Ready-to-use unit profile for the upstream normalized dilation coordinates. -/
def profile : Profile where
  test := φ 1
  nonnegative := nonneg 1
  mass := mass zero_lt_one
  compact := compact 1

end StressTensor.Bump
end
