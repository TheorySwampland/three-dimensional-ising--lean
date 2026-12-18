module

public import StressTensor.Extraction.Gap
public import StressTensor.Extraction.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Mass-one localized tensor windows converge on the full exterior
in L². The radius can vary through all positive real values. -/

@[expose] public section
noncomputable section
namespace StressTensor.Extraction

open Filter UniqueCFT.Radial Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Real (exp log)
open Shear (predict profile)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r ρ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ)

private theorem time_limit (ρ : ℝ) :
    Tendsto (fun r : ℝ => log ρ - log r) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (log ρ - b))] with r ht
  exact le_sub_comm.mpr ht

private theorem factor (hr : 0 < r) (hρ : 0 < ρ) :
    (ρ^3)⁻¹ * exp (3*(log ρ-log r)) = (r^3)⁻¹ := by
  rw [show 3*(log ρ-log r) = -(-(log ρ-log r)*3) by ring,
    Real.exp_neg, Shear.exponential_cube hr hρ]
  field_simp

include hμ in
theorem predict_scaled {F : Ambient μ} (hF : F ∈ localSpace μ (inside 1))
    (hr : 0 < r) (hb : r ≤ ρ) :
    predict ρ ((r^3)⁻¹ • move hcf.1 (-log r) F) =
      profile hcf.1 (exp (3*(log ρ-log r)) • S hcf.1 (log ρ-log r)
        ((sphere μ).orthogonalProjectionOnto F)) ρ := by
  have hρ := hr.trans_le hb
  have hi := move_inside hcf.1 hF (-log r)
  rw [neg_neg, Real.exp_log hr, mul_one] at hi
  have ht : 0 ≤ log ρ - log r := sub_nonneg.mpr (Real.log_le_log hr hb)
  rw [map_smul, Shear.predict_eq hμ hcf hρ (Shear.inside_mono hb hi),
    shell_apply, ← move_add, ← sub_eq_add_neg, ← S_project hμ hcf ht hF,
    profile, coe_smul_of_tower, map_smul, smul_smul, factor hr hρ]

namespace Window

variable (U : Window hμ)

def ambient : Tensor →ₗ[ℝ] Ambient μ := (sphere μ).subtype.comp U.read

theorem ambient_inside (A : Tensor) : U.ambient A ∈ localSpace μ (inside 1) :=
  below_inside μ (U.read A).property

@[simp] theorem project_ambient (A : Tensor) :
    (sphere μ).orthogonalProjectionOnto (U.ambient A) = U.read A :=
  Subtype.ext (starProjection_eq_self_iff.mpr (U.read A).property)

theorem predict_limit (A : Tensor) {F : Ambient μ} (hF : F ∈ localSpace μ (inside 1))
    (hu : (sphere μ).orthogonalProjectionOnto F = U.read A) (hρ : 0 < ρ) :
    Tendsto (fun r : ℝ => predict ρ ((r^3)⁻¹ • move hcf.1 (-log r) F)) (𝓝[>] 0)
      (𝓝 (profile hcf.1 ((U.response hcf).W A) ρ)) := by
  have ht := (U.scaled_limit hcf A).comp (time_limit ρ)
  have hp : Continuous (fun u : Space μ => profile hcf.1 u ρ) :=
    (continuous_const (y := (ρ^3)⁻¹)).smul ((move hcf.1 (-log ρ)).continuous.comp
      (show Continuous (fun u : Space μ => u.val) from continuous_subtypeVal))
  rw [U.response_W]
  refine ((hp.tendsto _).comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)] with r hr hb
  simp only [Function.comp_apply, predict_scaled (hμ := hμ) hcf hF hr (show r < ρ from hb).le, hu]

theorem limit (A : Tensor) (hρ : 0 < ρ) :
    Tendsto (fun r : ℝ => predict ρ ((r^3)⁻¹ • move hcf.1 (-log r) (U.ambient A))) (𝓝[>] 0)
      (𝓝 (profile hcf.1 ((U.response hcf).W A) ρ)) :=
  U.predict_limit hcf A (U.ambient_inside A) (U.project_ambient A) hρ

end Window
end StressTensor.Extraction
end
