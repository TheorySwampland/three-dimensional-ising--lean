module

public import UniqueCFT.Conformal.Radial.Descendant
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Module

/-! Line derivatives of an inserted radial mode are linear in their
direction. Use a fixed inner radius and contractivity of transmission
to compare slopes with moving and stationary centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open QFTInfra.Foundation UniqueCFT.Radial Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {w : Space μ}

theorem transmit_tendsto {ι : Type*} {l : Filter ι} {v : ι → Space μ}
    {c : ι → Point 2} {z : Point 2} (hs : IsScaleCovariant μ Δ)
    (r : ℝ) (hc : Tendsto c l (𝓝 z)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => transmit hμ hs (c i) r (v i)) l (𝓝 (transmit hμ hs z r w)) := by
  refine (((transmit_continuous hμ hs r w).tendsto z).comp hc).congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (tendsto_iff_dist_tendsto_zero.mp hv)
  rw [Function.comp_apply, dist_comm, dist_eq_norm, ← map_sub, dist_eq_norm]
  exact transmit_bound hμ hs _ _ _

private theorem small_half (u : Point 2) :
    ∀ᶠ t : ℝ in 𝓝 0, 1/2 + radius (t • u) ≤ 1 := by
  have he : Continuous (fun t : ℝ => 1/2 + radius (t • u)) := by unfold radius; fun_prop
  exact (he.tendsto 0).eventually (ge_mem_nhds (by norm_num [radius]))

private theorem translated_slope (hw : Mode hcf.1 d w) (u v : Point 2) :
    Tendsto (fun t : ℝ => t⁻¹ • (fieldAt hμ hcf.1 d w (t • (u + v)) -
        fieldAt hμ hcf.1 d w (t • u))) (𝓝[≠] 0)
      (𝓝 ((((1/2 : ℝ) ^ d)⁻¹) • transmit hμ hcf.1 0 (1/2)
        (descendant hμ hcf.1 d ((2 : ℝ) • v) w))) := by
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t • u) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hv := (fieldAt_line_deriv hμ hcf hw ((2 : ℝ) • v)).tendsto_slope_zero
  simp only [zero_add, zero_smul, fieldAt_zero] at hv
  have h := (transmit_tendsto hμ hcf.1 (1/2) ht hv).const_smul (((1/2 : ℝ) ^ d)⁻¹)
  refine h.congr' ?_
  have hr : (0 : ℝ) < 1/2 := by norm_num
  filter_upwards [(small_half u).filter_mono nhdsWithin_le_nhds,
    (small_line ((2 : ℝ) • v)).filter_mono nhdsWithin_le_nhds] with t hu htv
  have hcenter : transmit hμ hcf.1 (t • u) (1/2) w =
      (1/2 : ℝ) ^ d • fieldAt hμ hcf.1 d w (t • u) := by
    rw [fieldAt_eq hμ hcf hw hr hu, smul_inv_smul₀ (Real.rpow_pos_of_pos hr d).ne']
  erw [map_smul, map_sub, transmit_field hμ hcf hw hr hu htv, hcenter,
    show t • u + (1/2 : ℝ) • t • (2 : ℝ) • v = t • (u+v) by module,
    ← smul_sub, smul_comm t⁻¹, inv_smul_smul₀ (Real.rpow_pos_of_pos hr d).ne']

theorem descendant_add_direction (hw : Mode hcf.1 d w) (u v : Point 2) :
    descendant hμ hcf.1 d (u+v) w =
      descendant hμ hcf.1 d u w + descendant hμ hcf.1 d v w := by
  have hv := (fieldAt_line_deriv hμ hcf hw v).tendsto_slope_zero
  simp only [zero_add, zero_smul] at hv
  have hs := translated_slope hμ hcf hw u v
  have h0 := translated_slope hμ hcf hw 0 v
  simp only [zero_add, smul_zero] at h0
  rw [tendsto_nhds_unique h0 hv] at hs
  have hu := (fieldAt_line_deriv hμ hcf hw u).tendsto_slope_zero
  have huv := (fieldAt_line_deriv hμ hcf hw (u+v)).tendsto_slope_zero
  simp only [zero_add, zero_smul] at hu huv
  refine tendsto_nhds_unique huv ((hu.add hs).congr fun t => ?_)
  rw [← smul_add, add_comm, sub_add_sub_cancel]

theorem descendant_smul_direction (hw : Mode hcf.1 d w) (s : ℝ) (u : Point 2) :
    descendant hμ hcf.1 d (s • u) w = s • descendant hμ hcf.1 d u w := by
  have h : HasDerivAt (fun t : ℝ => t*s) s 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const s
  apply (fieldAt_line_deriv hμ hcf hw (s • u)).unique
  simpa only [Function.comp_def, smul_smul] using
    (fieldAt_line_deriv hμ hcf hw u).scomp_of_eq 0 h (zero_mul s).symm

theorem descendant_direction (hw : Mode hcf.1 d w) (s t : ℝ) (u v : Point 2) :
    descendant hμ hcf.1 d (s • u + t • v) w =
      s • descendant hμ hcf.1 d u w + t • descendant hμ hcf.1 d v w := by
  rw [descendant_add_direction hμ hcf hw, descendant_smul_direction hμ hcf hw,
    descendant_smul_direction hμ hcf hw]

end StressTensor.Unitarity
end
