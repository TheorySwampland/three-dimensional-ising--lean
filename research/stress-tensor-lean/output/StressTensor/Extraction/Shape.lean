module

public import StressTensor.Extraction.Main
public import StressTensor.Native.Shape

/-! Read the response from a bounded exterior functional on one unit
window. Its third mode supplies the point representative. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Shape

open Filter UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Real (log)
open Shear (predict profile)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ ρ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (U : Shape hμ) (hcf : IsConformalField μ Δ)

def window : Extraction.Window hμ :=
  ⟨U.W, U.W_even, U.W_mirror, U.W_symmetric, U.W_traceless⟩

def point : Response hμ hcf.1 := U.window.response hcf

@[simp] theorem window_read (A : Tensor) : U.window.read A = U.W A := rfl

@[simp] theorem point_W (A : Tensor) :
    (U.point hcf).W A = component hcf.1 3 (U.W A) :=
  U.window.response_W hcf A

theorem point_traceless : (U.point hcf).W 1 = 0 := by
  rw [U.point_W,U.W_traceless,map_zero]

theorem window_limit (A : Tensor) (hρ : 0 < ρ) :
    Tendsto (fun r : ℝ => predict ρ ((r^3)⁻¹ • move hcf.1 (-log r) (U.W A).val)) (𝓝[>] 0)
      (𝓝 (profile hcf.1 ((U.point hcf).W A) ρ)) :=
  U.window.limit hcf A hρ

theorem eval_limit (A : Tensor) (G : Outer μ) :
    Tendsto (fun t : ℝ =>
      Real.exp (3*t) * ⟪move hcf.1 t (U.W A).val, G.val⟫) atTop
      (𝓝 ((U.point hcf).eval A G)) := by
  rw [← (U.point hcf).toExteriorForm.W_outer hμ hcf, U.point_W]
  have ht := ((sphere μ).subtypeL.continuous.tendsto _).comp (U.window.scaled_limit hcf A)
  refine (ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := G.val))).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht₀
  change ⟪(Real.exp (3*t) • S hcf.1 t (U.W A)).val,G.val⟫ = _
  rw [Submodule.coe_smul_of_tower, real_inner_smul_left, S_apply,
    separation hμ hcf _ (inward hcf.1 ht₀ (below_inside μ (U.W A).property)) _ G.property,
    ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr
      ((sphere μ).starProjection_apply_mem _)]
  rfl

end StressTensor.Native.Shape
end
