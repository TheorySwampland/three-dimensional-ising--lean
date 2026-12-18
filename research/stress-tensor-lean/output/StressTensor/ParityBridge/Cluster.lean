module

public import StressTensor.ParityBridge.Vacuum
public import StressTensor.ParityBridge.Localization
import Mathlib.Tactic.Linarith

/-! Dilation mixing between a bounded interior record and a record away
from zero, with arbitrary original radii. Only completed local measurability
of the records is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.ParityBridge

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling UniqueCFT.Radial UniqueCFT.Signed
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {x y : Ambient μ} {r R : ℝ}

theorem projection_mean (x : Ambient μ) :
    (∫ ω, ((sphere μ).orthogonalProjectionOnto x).val ω ∂μ.toMeasure) =
      ∫ ω, x ω ∂μ.toMeasure := by
  rw [mean_vacuum, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact (integral_vector x).symm

theorem cluster_unit (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (hx : x ∈ localSpace μ (inside 1)) (hy : y ∈ localSpace μ (outside 1)) :
    Tendsto (fun t => ⟪move hcf.1 t x, y⟫) atTop
      (𝓝 ((∫ ω, x ω ∂μ.toMeasure) * ∫ ω, y ω ∂μ.toMeasure)) := by
  have h := transfer_inner hμ hcf ((sphere μ).orthogonalProjectionOnto x)
    ((sphere μ).orthogonalProjectionOnto y)
  rw [projection_mean, projection_mean] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [S_project hμ hcf ht hx]
  exact (separation hμ hcf _ (inward hcf.1 ht hx) _ hy).symm

theorem cluster_local (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (hR : 0 < R) (hr : 0 < r) (hx : x ∈ localSpace μ (inside R))
    (hy : y ∈ localSpace μ (outside r)) :
    Tendsto (fun t => ⟪move hcf.1 t x, y⟫) atTop
      (𝓝 ((∫ ω, x ω ∂μ.toMeasure) * ∫ ω, y ω ∂μ.toMeasure)) := by
  have hi := move_inside hcf.1 hx (Real.log R)
  have ho := move_outside hcf.1 hy (Real.log r)
  rw [Real.exp_neg, Real.exp_log hR, inv_mul_cancel₀ hR.ne'] at hi
  rw [Real.exp_neg, Real.exp_log hr, inv_mul_cancel₀ hr.ne'] at ho
  have h := cluster_unit hμ hcf hi ho
  rw [mean_move, mean_move] at h
  have hτ : Tendsto (fun t : ℝ => Real.log r + t - Real.log R) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b + Real.log R - Real.log r)] with t ht
    linarith
  refine (h.comp hτ).congr fun t => ?_
  simp only [Function.comp_apply, ← move_add, sub_add_cancel]
  rw [move_add hcf.1 (Real.log r) t]
  exact (move hcf.1 (Real.log r)).inner_map_map _ _

theorem cluster (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {u v : TemperedField → ℝ} (hu : MemLp u 2 μ.toMeasure) (hv : MemLp v 2 μ.toMeasure)
    (hi : ∃ R : ℝ, 0 < R ∧ AEStronglyMeasurable[localField (inside R)] u μ.toMeasure)
    (ho : ∃ r : ℝ, 0 < r ∧ AEStronglyMeasurable[localField (outside r)] v μ.toMeasure) :
    Tendsto (fun t => ∫ ω, u (sample Δ t ω) * v ω ∂μ.toMeasure) atTop
      (𝓝 ((∫ ω, u ω ∂μ.toMeasure) * ∫ ω, v ω ∂μ.toMeasure)) := by
  obtain ⟨R,hR,hx⟩ := hi
  obtain ⟨r,hr,hy⟩ := ho
  have hx' : hu.toLp u ∈ localSpace μ (inside R) :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hx.congr hu.coeFn_toLp.symm)
  have hy' : hv.toLp v ∈ localSpace μ (outside r) :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hy.congr hv.coeFn_toLp.symm)
  have h := cluster_local hμ hcf hR hr hx' hy'
  rw [integral_congr_ae hu.coeFn_toLp, integral_congr_ae hv.coeFn_toLp] at h
  refine h.congr fun t => ?_
  rw [← integral_product]
  refine integral_congr_ae ?_
  filter_upwards [move_ae hcf.1 t (hu.toLp u), hv.coeFn_toLp,
    (sample_preserving hcf.1 t).quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp] with ω hω hw he
  exact congrArg₂ (· * ·) (hω.trans he) hw

end StressTensor.ParityBridge
end
