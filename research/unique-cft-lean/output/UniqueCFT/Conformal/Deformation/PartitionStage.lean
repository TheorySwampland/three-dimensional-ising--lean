module

public import UniqueCFT.Conformal.Deformation.PartitionOrder
public import UniqueCFT.Conformal.Deformation.Buffer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Consecutive stages of the displacement path. One formula works in
the global grid and after recentering and scaling a single chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling

variable {w B r : ℝ} {x z : Space} {φ : Space → ℝ}

private theorem cutoffAt_scaled (hr : 0 < r)
    (h : CutoffAt w B φ (r⁻¹ • (x - z))) :
    CutoffAt (r * w) B (fun y => φ (r⁻¹ • (y - z))) x := by
  have hg : DifferentiableAt ℝ (fun y : Space => y - z) x := differentiableAt_id.sub_const _
  refine ⟨h.mem, h.smooth.comp x ((contDiffAt_id.sub contDiffAt_const).const_smul _), ?_⟩
  change ‖fderiv ℝ (φ ∘ (r⁻¹ • fun y => y - z)) x‖ ≤ _
  rw [fderiv_comp x (h.smooth.differentiableAt one_ne_zero) (hg.const_smul _),
    fderiv_const_smul hg, fderiv_sub_const, fderiv_fun_id]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le)
    (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right h.derivative (inv_nonneg.mpr hr.le)).trans_eq ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

private theorem scaled_distance (hr : 0 < r) (x z y : Space) :
    ‖x - (z + r • y)‖ = r * ‖r⁻¹ • (x - z) - y‖ := by
  rw [← sub_sub]
  rw [show r * ‖r⁻¹ • (x - z) - y‖ = ‖r • (r⁻¹ • (x - z) - y)‖ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr], smul_sub, smul_inv_smul₀ hr.ne']

/-- Stage t, using the translated and rescaled grid with base radius r. -/
def stage (N K : ℕ) (r : ℝ) (z : Space) (t : ℕ) (x : Space) : ℝ :=
  progress (gridCutoff N) (patchPrefix N K t) (r⁻¹ • (x - z))

variable {N K j t : ℕ} {p : Position}

theorem stage_zero (N K : ℕ) (r : ℝ) (z x : Space) : stage N K r z 0 x = 0 := by
  rw [stage, patchPrefix_zero, progress_empty]

theorem stage_end (hN : 0 < N) (hx : r⁻¹ • (x - z) ∈ cube (2 ^ K)) :
    stage N K r z (patchOffset (layerSize N) (K + 1)) x = 1 := by
  rw [stage, patchPrefix_end]
  exact gridCutoff_progress hN hx

theorem stage_mem (N K : ℕ) (r : ℝ) (z : Space) (t : ℕ) (x : Space) :
    0 ≤ stage N K r z t x ∧ stage N K r z t x ≤ 1 :=
  progress_mem fun _ _ => cutoff_mem _ _ _

theorem stage_contDiff (N K : ℕ) (r : ℝ) (z : Space) (t : ℕ) :
    ContDiff ℝ 1 (stage N K r z t) := by
  have hc : ContDiff ℝ 1 (progress (gridCutoff N) (patchPrefix N K t)) :=
    progress_contDiff fun _ _ => cutoff_contDiff _ _
  exact hc.comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem stage_cutoff (hN : 8 ≤ N) (hr : 0 < r) (hp : p ∈ grid N K)
    (hx : ‖x - (z + r • patchCenter N p)‖ ≤ 4 * (r * width N p.1)) (t : ℕ) :
    CutoffAt (r * width N p.1) overlapBound (stage N K r z t) x := by
  rw [scaled_distance hr, mul_left_comm (4 : ℝ), mul_le_mul_iff_right₀ hr] at hx
  exact cutoffAt_scaled hr (grid_progress_bound hN hp (patchPrefix_subset N K t) hx)

theorem stage_support (hN : 0 < N) (hr : 0 < r) (hp : p ∈ grid N K)
    (hx : r * width N p.1 ≤ ‖x - (z + r • patchCenter N p)‖) :
    stage N K r z (patchTime N p) x = stage N K r z (patchTime N p + 1) x := by
  rw [scaled_distance hr, mul_le_mul_iff_right₀ hr] at hx
  unfold stage
  rw [patchPrefix_next hp, progress_insert (notMem_patchPrefix _ _ _)
    (show gridCutoff N p (r⁻¹ • (x - z)) = 0 from cutoff_zero (width_pos hN _) hx)]

theorem stage_radius (hN : 8 ≤ N) (hr : 0 < r) (hp : p ∈ grid N K)
    (hx : ‖x - (z + r • patchCenter N p)‖ ≤ 4 * (r * width N p.1)) :
    ‖x - z‖ ≤ 3 * r * patchRadius p.1 := by
  have h := norm_sub_le_norm_sub_add_norm_sub x (z + r • patchCenter N p) z
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at h
  linarith [mul_le_mul_of_nonneg_left (four_width_le hN p.1) hr.le,
    mul_le_mul_of_nonneg_left (patchCenter_norm_le (by omega) hp) hr.le,
    mul_nonneg hr.le (zero_le_one.trans (patchRadius_ge_one p.1))]

/-- Each step has a single buffered support box. -/
theorem stage_step (hN : 8 ≤ N) (hr : 0 < r) (z : Space) (hj : j ≤ K) (ht : t < layerSize N j)
    {b c : Space} (hb : ‖b‖ * (3 * r * patchRadius j) ≤ 1 / 16)
    (hc : ‖c‖ * (3 * r * patchRadius j) ≤ 1 / 16)
    (hsmall : 300 * (3 * r * patchRadius j) * ‖b‖ +
      patchCost (3 * r * patchRadius j) (r * width N j) overlapBound b c < 1 / 2) :
    ∃ p ∈ grid N K, p.1 = j ∧
      PatchStep (3 * r * patchRadius j) (r * width N j) overlapBound z b c (z + r • patchCenter N p)
      (stage N K r z (patchOffset (layerSize N) j + t))
      (stage N K r z (patchOffset (layerSize N) j + t + 1)) := by
  obtain ⟨p, hp, rfl, he⟩ := patchTime_exists hj ht
  rw [← he]
  have hw := width_pos (show 0 < N by omega) p.1
  have hs : r * width N p.1 ≤ 3 * r * patchRadius p.1 := by
    linarith [mul_le_mul_of_nonneg_left (four_width_le hN p.1) hr.le, mul_pos hr hw]
  refine ⟨p, hp, rfl,
    ⟨mul_pos hr hw, hs, overlapBound_ge_one, hb, hc⟩,
    fun _ hx => stage_radius hN hr hp hx, fun _ hx => stage_cutoff hN hr hp hx _,
    fun _ hx => stage_cutoff hN hr hp hx _, (stage_contDiff _ _ _ _ _).continuous.measurable,
    (stage_contDiff _ _ _ _ _).continuous.measurable, ?_, hsmall⟩
  exact fun _ hx => stage_support (by omega) hr hp hx

end UniqueCFT.Observation.Deformation
end
