module

public import StressTensor.IsingIII.WardCharge.Conformal.Geometry
import StressTensor.Ward.Test
import StressTensor.Charge.Window.Strain
import StressTensor.Charge.Response
import Mathlib.Tactic.Ring

/-! The conformal Killing equation for a compactly localized velocity.
The scalar part of the strain disappears in the original lattice test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {χ : RealTest} {u : Point 2} {c : ℝ}
    {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {T : StressInsertion} {m : ℕ}

/-- Localize all components of the same generator by the given cutoff. -/
def field (g : Generator) (χ : RealTest) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (i : Fin 3) : RealTest :=
  let f := fun u => ConformalCharge.velocity g u i * χ u
  have hfc : HasCompactSupport f := hc.mul_left
  have hfs : ContDiff ℝ ∞ f := (contDiff_pi.mp (velocity_smooth g) i).mul χ.smooth'
  hfc.toSchwartzMap hfs

theorem field_apply (g : Generator) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (i : Fin 3) (u : Point 2) : field g χ hc i u = ConformalCharge.velocity g u i * χ u :=
  rfl

theorem field_compact (g : Generator) (hc : HasCompactSupport (χ : Point 2 → ℝ)) :
    IsCompactFamily (field g χ hc) :=
  fun _ => hc.mul_left

theorem partial_field (g : Generator) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (u : Point 2) (i j : Fin 3) :
    partialTest i (field g χ hc j) u =
      ConformalCharge.velocity g u j * partialTest i χ u +
        χ u * (dilation g u * ((Pi.single i 1 : Point 2) j) + rotation g u j i) := by
  have hv := (contDiff_pi.mp (velocity_smooth g) j).differentiable (by simp) u
  have hd := hv.hasFDerivAt.fun_mul (χ.differentiable u).hasFDerivAt
  rw [Ward.partial_apply, Ward.partial_apply,
    show (field g χ hc j : Point 2 → ℝ) =
      (fun x => ConformalCharge.velocity g x j * χ x) from rfl, hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, partial_velocity]

theorem strain_field (g : Generator) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (u : Point 2) :
    strain (field g χ hc) u = strainWindow g χ u + (χ u * dilation g u) • (1 : Tensor) := by
  ext i j
  have hsk : rotation g u j i = -rotation g u i j :=
    congrArg (fun A : Tensor => A i j) (rotation_skew g u)
  simp only [strain, strainWindow, Matrix.of_apply, partial_field, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [hsk]
  by_cases h : i = j
  · subst j
    simp only [Pi.single_eq_same, Matrix.one_apply_eq]
    ring
  simp only [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), Matrix.one_apply_ne h]
  ring

theorem window_test (g : Generator) (hc : HasCompactSupport (χ : Point 2 → ℝ)) :
    IsTensorTest (strainWindow g χ) := by
  have ht := Charge.Window.subtract_scalar_test (Ward.strain_test (field_compact g hc))
    hc.mul_right (χ.smooth'.mul (dilation_smooth g))
  simpa only [strain_field, Pi.mul_apply, add_sub_cancel_right] using ht

theorem window_continuous (g : Generator) (hc : HasCompactSupport (χ : Point 2 → ℝ)) :
    Continuous (strainWindow g χ) :=
  continuous_pi fun i => continuous_pi fun j => ((window_test g hc).2.2 i j).continuous

theorem outside_window (g : Generator) (h : (χ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => c) :
    u ∉ tsupport (strainWindow g χ) := by
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  filter_upwards [h.eventuallyEq_nhds] with x hx
  ext i j
  simp [strainWindow, Ward.partial_apply, hx.fderiv_eq]

theorem divergence_local (g : Generator) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (h : (χ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => c) :
    divergence (field g χ hc) u = 3 * c * dilation g u := by
  rw [← Ward.trace_strain, strain_field, image_eq_zero_of_notMem_tsupport (outside_window g h),
    zero_add, h.eq_of_nhds, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

/-- The lattice trace identity identifies the two smeared readings even
when the velocity overlaps a magnetic test. -/
theorem smeared_window (hl : HasSmearedLimit ν z ℓ T)
    {f : Fin m → RealTest} (hf : IsCompactFamily f)
    (g : Generator) (hc : HasCompactSupport (χ : Point 2 → ℝ)) :
    T.smeared m (strainWindow g χ) f = T.smeared m (strain (field g χ hc)) f :=
  (Charge.discard_scalar hl hf (Ward.strain_test (field_compact g hc))
    (window_test g hc) (strain_field g hc)).symm

end StressTensor.IsingIII.WardCharge.Conformal
end
