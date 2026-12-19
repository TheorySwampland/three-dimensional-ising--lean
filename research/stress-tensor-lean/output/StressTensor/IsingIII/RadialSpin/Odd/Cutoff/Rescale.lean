module

public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Basic
import UniqueCFT.Conformal.Radial.Strong
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! Transport a test to a positive radius at an arbitrary center. The
derivative gains one inverse radius. Both topological supports transform
by the same affine preimage. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff
open UniqueCFT.Radial (radius_scale)

def rescale (χ : RealTest) (q : Point 2) (r : ℝ)
    (hc : HasCompactSupport (χ : Point 2 → ℝ)) (hr : 0 < r) : RealTest :=
  let g := fun x : Point 2 => χ (r⁻¹ • (x - q))
  have hgc : HasCompactSupport g :=
    (hc.comp_smul (inv_ne_zero hr.ne')).comp_homeomorph (Homeomorph.subRight q)
  have hgs : ContDiff ℝ ∞ g := χ.smooth'.comp (by fun_prop)
  hgc.toSchwartzMap hgs

variable {χ : RealTest} {r : ℝ} (q : Point 2)
    (hc : HasCompactSupport (χ : Point 2 → ℝ)) (hr : 0 < r)

theorem rescale_apply (x : Point 2) :
    rescale χ q r hc hr x = χ (r⁻¹ • (x - q)) := rfl

theorem rescale_compact : HasCompactSupport ⇑(rescale χ q r hc hr) :=
  (hc.comp_smul (inv_ne_zero hr.ne')).comp_homeomorph (Homeomorph.subRight q)

theorem rescale_support :
    tsupport ⇑(rescale χ q r hc hr) = (fun x => r⁻¹ • (x - q)) ⁻¹' tsupport ⇑χ := by
  let e : Point 2 ≃L[ℝ] Point 2 :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))
  let f := (Homeomorph.subRight q).trans e.toHomeomorph
  change closure (Function.support (χ ∘ f)) = f ⁻¹' closure (Function.support ⇑χ)
  rw [Function.support_comp_eq_preimage, f.preimage_closure]

theorem rescale_partial (i : Fin 3) (x : Point 2) :
    partialTest i (rescale χ q r hc hr) x = r⁻¹ * partialTest i χ (r⁻¹ • (x - q)) := by
  have hd : HasFDerivAt (fun y : Point 2 => r⁻¹ • (y - q))
      (r⁻¹ • ContinuousLinearMap.id ℝ (Point 2)) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const q).const_smul r⁻¹
  have he := (χ.hasFDerivAt _).comp x hd
  rw [Ward.partial_apply, Ward.partial_apply,
    show ⇑(rescale χ q r hc hr) = χ ∘ (fun y => r⁻¹ • (y - q)) from rfl, he.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]

theorem rescale_partial_support (i : Fin 3) :
    tsupport ⇑(partialTest i (rescale χ q r hc hr)) =
      (fun x => r⁻¹ • (x - q)) ⁻¹' tsupport ⇑(partialTest i χ) := by
  rw [← rescale_support q (Ward.partial_compact i hc) hr]
  apply congrArg closure
  ext x
  simp [Function.mem_support, rescale_partial, rescale_apply, hr.ne']

theorem rescale_local {x : Point 2} {c : ℝ}
    (he : (χ : Point 2 → ℝ) =ᶠ[𝓝 (r⁻¹ • (x - q))] fun _ => c) :
    ⇑(rescale χ q r hc hr) =ᶠ[𝓝 x] fun _ => c :=
  he.comp_tendsto ((show Continuous (fun y : Point 2 => r⁻¹ • (y - q)) from
    by fun_prop).tendsto x)

namespace Cutoff

variable (h : Cutoff χ) {x : Point 2}

theorem rescale_one (hx : radius (x - q) ≤ r/8) :
    ⇑(rescale χ q r h.compact hr) =ᶠ[𝓝 x] fun _ => 1 := by
  apply rescale_local
  apply h.one
  rwa [radius_scale (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one_div]

theorem rescale_zero (hx : r/4 ≤ radius (x - q)) :
    ⇑(rescale χ q r h.compact hr) =ᶠ[𝓝 x] fun _ => 0 := by
  apply rescale_local
  apply h.zero
  rwa [radius_scale (inv_pos.mpr hr), le_inv_mul_iff₀ hr, mul_one_div]

theorem rescale_support (i : Fin 3) :
    tsupport ⇑(partialTest i (rescale χ q r h.compact hr)) ⊆
      {x | r/8 < radius (x - q) ∧ radius (x - q) < r/4} := by
  rw [rescale_partial_support]
  intro x hx
  have he := h.support i (show r⁻¹ • (x - q) ∈ tsupport ⇑(partialTest i χ) from hx)
  simpa only [Set.mem_ofPred_eq, radius_scale (inv_pos.mpr hr), lt_inv_mul_iff₀ hr,
    inv_mul_lt_iff₀ hr, mul_one_div] using he

end Cutoff
end StressTensor.IsingIII.RadialSpin.Odd
end
