module

public import StressTensor.IsingIII.RealTime.Test
public import StressTensor.IsingIII.RealTime.Oscillation.Field.Derivative
import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz

/-! Differentiation of translations of a smeared field at fixed smooth
input. The difference quotients converge in every Hamiltonian graph norm.
The result applies to stress and magnetic windows simultaneously. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.PointMatrix

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped InnerProductSpace Topology ContDiff SchwartzMap

variable {R : WightmanFamily 2} (P : PointMatrix R) {x : GNS.space R}

theorem test_slope (v : Point 2) (f : 𝓢(Point 2, ℂ)) :
    Tendsto (fun t : ℝ => t⁻¹ • (f.compSubConstCLM ℂ (t • v) - f))
      (𝓝[≠] 0) (𝓝 (LineDeriv.lineDerivOp (-v) f)) := by
  have hh (t : ℝ) : SCV.translateSchwartz (t • (-v)) f = f.compSubConstCLM ℂ (t • v) := by
    ext y
    rw [SCV.translateSchwartz_apply, SchwartzMap.compSubConstCLM_apply, smul_neg, sub_eq_add_neg]
  simpa only [hh] using OSReconstruction.tendsto_diffQuotient_translateSchwartz_zero f (-v)

theorem translated_test_deriv (a v : Point 2) (f : 𝓢(Point 2, ℂ)) :
    LineDeriv.lineDerivOp (-v) (f.compSubConstCLM ℂ a) =
      (LineDeriv.lineDerivOp (-v) f).compSubConstCLM ℂ a := by
  ext y
  rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact DFunLike.congr_fun (fderiv_comp_sub (𝕜 := ℝ) (f := f) (x := y) a) _

theorem field_slope_zero (v : Point 2) (f : 𝓢(Point 2, ℂ)) (hx : Smooth R x) (k : ℕ) :
    Tendsto (fun s : ℝ => graphNorm k
      (s⁻¹ • (P.field (f.compSubConstCLM ℂ (s • v)) x - P.field f x) -
        P.field (LineDeriv.lineDerivOp (-v) f) x)) (𝓝[≠] 0) (𝓝 0) := by
  let L := (P.test hx).restrictScalars ℝ
  have ht := P.test_tendsto (test_slope v f) hx k
  change Tendsto (fun s : ℝ => graphNorm k
    (L (s⁻¹ • (f.compSubConstCLM ℂ (s • v) - f)) - L (LineDeriv.lineDerivOp (-v) f)))
      (𝓝[≠] 0) (𝓝 0) at ht
  simp only [map_smul, map_sub] at ht
  exact ht

theorem field_slope (v : Point 2) (f : 𝓢(Point 2, ℂ)) (hx : Smooth R x) (t : ℝ) (k : ℕ) :
    Tendsto (fun s : ℝ => graphNorm k
      (s⁻¹ • (P.field (f.compSubConstCLM ℂ ((t+s) • v)) x -
        P.field (f.compSubConstCLM ℂ (t • v)) x) -
        P.field ((LineDeriv.lineDerivOp (-v) f).compSubConstCLM ℂ (t • v)) x))
      (𝓝[≠] 0) (𝓝 0) := by
  simpa only [SchwartzMap.compSubConstCLM_comp, translated_test_deriv, add_smul] using
    P.field_slope_zero v (f.compSubConstCLM ℂ (t • v)) hx k

theorem field_deriv (v : Point 2) (f : 𝓢(Point 2, ℂ)) (hx : Smooth R x) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P.field (f.compSubConstCLM ℂ (s • v)) x)
      (P.field ((LineDeriv.lineDerivOp (-v) f).compSubConstCLM ℂ (t • v)) x) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (P.field_slope v f hx t 0)

theorem field_iterated (v : Point 2) (f : 𝓢(Point 2, ℂ)) (hx : Smooth R x) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ => P.field (f.compSubConstCLM ℂ (s • v)) x) =
      fun s : ℝ => P.field
        (((fun g : 𝓢(Point 2, ℂ) => LineDeriv.lineDerivOp (-v) g)^[k] f).compSubConstCLM ℂ
          (s • v)) x := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun t => (P.field_deriv v _ hx t).deriv

theorem translated_smooth (v : Point 2) (f : 𝓢(Point 2, ℂ)) (hx : Smooth R x) :
    ContDiff ℝ ∞ (fun s : ℝ => P.field (f.compSubConstCLM ℂ (s • v)) x) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k _
  rw [P.field_iterated v f hx k]
  exact fun t => (P.field_deriv v _ hx t).differentiableAt

end StressTensor.IsingIII.RealTime.PointMatrix
end
