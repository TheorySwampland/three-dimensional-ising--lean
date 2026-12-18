module

public import StressTensor.Native.Pair
public import StressTensor.Native.Frame
import UniqueCFT.Conformal.Radial.TurnKernel

/-! A distant test on the third axis detects either normalized channel
with a positive pairing of known size. No nearest-neighbour formula for
the stress tensor has entered the construction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

open UniqueCFT.Coupling (shiftLp)
open Shear

variable {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) {r s b : ℝ} {u : Space μ}

theorem third_reflected (hu : Sector hμ u) {y : Point 2}
    (hy : (mirror y).motion (axis 2) = axis 2) :
    reflect hμ (axis 2) (reflect hμ y u) = reflect hμ y u := by
  apply (reflect hμ y).injective
  rw [reflect_conjugate, hy, hu.third, reflect_twice]

theorem normal_pair (hu : UniqueCFT.Radial.Primary hμ hcf.1 3 u)
    (ht : reflect hμ (axis 2) u = u)
    (hr : 0 < r) (hs : 0 < s) (hd : r + s ≤ b) :
    ⟪cube r (profile hcf.1 u r),shiftLp hμ (b • axis 2) (cube s (profile hcf.1 u s))⟫ =
      ‖u‖^2 / b^6 := by
  have hb := (add_pos hr hs).trans_le hd
  have e : dist (b • axis 2) (0 : Point 2) = b := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hb, axis,
      Pi.norm_single, norm_one, mul_one]
  have h := cube_primary_pair hμ hcf hu hu hr hs (hd.trans e.ge)
  rw [shiftLp_zero, sub_zero, radius_axis_smul _ hb,
    reflect_normal_smul _ _ hb.ne', ht, real_inner_self_eq_norm_sq] at h
  exact h

theorem cubeProfile_eq (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (y : Point 2) (u : Space μ) (r : ℝ) :
    cubeProfile hμ hs y u r = cube r (profile hs (reflect hμ y u) r) := by
  rw [cubeProfile, profile, profile, map_smul, reflectLp_move, reflect_val]

theorem unit_pair (hu : Direction hμ hcf.1 u) (hn : ‖u‖ = 1)
    {y : Point 2} (hy : (mirror y).motion (axis 2) = axis 2)
    (hr : 0 < r) (hs : 0 < s) (hd : r + s ≤ 1) :
    ⟪cubeProfile hμ hcf.1 y u r,
      shiftLp hμ (axis 2) (cubeProfile hμ hcf.1 y u s)⟫ = 1 := by
  have h := normal_pair hcf
    ((hu.sector.primary hu.mode le_rfl).reflect_primary hμ y)
    (third_reflected hu.sector hy) hr hs hd
  rw [one_smul, LinearIsometry.norm_map, hn, one_pow, one_pow, div_one] at h
  rw [cubeProfile_eq, cubeProfile_eq]
  exact h

theorem unit_pair_pos (hu : Direction hμ hcf.1 u) (hn : ‖u‖ = 1)
    {y : Point 2} (hy : y = 0 ∨ y = tilt) :
    0 < ⟪cubeProfile hμ hcf.1 y u (1/8),
      shiftLp hμ (axis 2) (cubeProfile hμ hcf.1 y u (1/8))⟫ := by
  have he : (mirror y).motion (axis 2) = axis 2 := by
    rcases hy with rfl | rfl
    · simp [mirror_apply]
    exact tilt_third
  rw [unit_pair hcf hu hn he (by norm_num) (by norm_num) (by norm_num)]
  exact one_pos

namespace Response

variable (P : Response hμ hcf.1)

theorem face_primary : UniqueCFT.Radial.Primary hμ hcf.1 3 (P.W face) :=
  P.W_sector.primary (P.W_mode hcf face) le_rfl

theorem axial_primary : UniqueCFT.Radial.Primary hμ hcf.1 3 (P.W axial) := by
  rw [P.W_axial]
  exact ((P.face_primary hcf).reflect_primary hμ tilt).smul hμ 2

theorem stress_remote (V : Point 2 → ℝ → Ambient μ)
    {A : Tensor} (hA : P.W A = P.W face ∨ P.W A = P.W axial)
    (hr : 0 < r) (hs : 0 < s) (hd : r + s ≤ b) :
    ⟪(P.data V).stress 0 r A,(P.data V).stress (b • axis 2) s A⟫ = ‖P.W A‖^2 / b^6 := by
  rw [P.stress_zero, P.stress_image]
  rcases hA with h | h
  · rw [h]
    exact normal_pair hcf (P.face_primary hcf) P.W_sector.third hr hs hd
  rw [h]
  apply normal_pair hcf (P.axial_primary hcf) _ hr hs hd
  rw [P.W_axial, map_smul, third_reflected P.W_sector tilt_third]

end Response
end StressTensor.Native
end
