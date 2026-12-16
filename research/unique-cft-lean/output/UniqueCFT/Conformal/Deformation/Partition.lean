module

public import UniqueCFT.Observation.TilingGeometry
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth patch interpolation by successively suppressing the remaining
weight. A patch is one on the closed half-size cube and vanishes outside
the open full-size cube. All constants refer to a single fixed bump. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling

/-- Fixed bump in the sup norm of the physical three-dimensional space. -/
def patchBump : ContDiffBump (0 : Space) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem exists_patch_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x, ‖fderiv ℝ patchBump x‖ ≤ B := by
  have hc : ContDiff ℝ 1 (patchBump : Space → ℝ) := patchBump.contDiff
  obtain ⟨B, hB⟩ := (patchBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv one_ne_zero)
  exact ⟨max 1 B, le_max_left _ _, fun x => (hB x).trans (le_max_right _ _)⟩

/-- A scale-independent bound on the derivative of the fixed bump. -/
def patchBound : ℝ := exists_patch_bound.choose

theorem patchBound_ge_one : 1 ≤ patchBound := exists_patch_bound.choose_spec.1

theorem patchBound_pos : 0 < patchBound := zero_lt_one.trans_le patchBound_ge_one

def cutoff (w : ℝ) (c x : Space) : ℝ := patchBump (w⁻¹ • (x - c))

variable {w : ℝ} {c x : Space}

theorem cutoff_mem (w : ℝ) (c x : Space) : 0 ≤ cutoff w c x ∧ cutoff w c x ≤ 1 :=
  ⟨patchBump.nonneg, patchBump.le_one⟩

theorem cutoff_one (hw : 0 < w) (hx : ‖x - c‖ ≤ w / 2) : cutoff w c x = 1 := by
  apply patchBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw),
    inv_mul_le_iff₀ hw]
  change ‖x - c‖ ≤ w * (1 / 2)
  linarith

theorem cutoff_zero (hw : 0 < w) (hx : w ≤ ‖x - c‖) : cutoff w c x = 0 := by
  apply patchBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw),
    le_inv_mul_iff₀ hw]
  exact (mul_one w).le.trans hx

theorem cutoff_contDiff (w : ℝ) (c : Space) : ContDiff ℝ 1 (cutoff w c) :=
  patchBump.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem cutoff_derivative_zero (hw : 0 < w) (hx : w ≤ ‖x - c‖) :
    fderiv ℝ (cutoff w c) x = 0 := by
  apply IsLocalMin.fderiv_eq_zero
  exact Filter.Eventually.of_forall fun y => (cutoff_zero hw hx).le.trans (cutoff_mem _ _ y).1

theorem cutoff_derivative_le (hw : 0 < w) (c x : Space) :
    ‖fderiv ℝ (cutoff w c) x‖ ≤ patchBound / w := by
  have hg : DifferentiableAt ℝ (fun y : Space => y - c) x :=
    differentiableAt_id.sub_const _
  have hb : Differentiable ℝ (patchBump : Space → ℝ) :=
    (show ContDiff ℝ 1 (patchBump : Space → ℝ) from patchBump.contDiff).differentiable one_ne_zero
  change ‖fderiv ℝ ((patchBump : Space → ℝ) ∘ (w⁻¹ • fun y => y - c)) x‖ ≤ _
  rw [fderiv_comp x (hb _) (hg.const_smul w⁻¹), fderiv_const_smul hg,
    fderiv_sub_const, fderiv_fun_id]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), div_eq_mul_inv]
  exact mul_le_mul (exists_patch_bound.choose_spec.2 _)
    (mul_le_of_le_one_right (inv_nonneg.mpr hw.le) ContinuousLinearMap.norm_id_le)
    (by positivity) patchBound_pos.le

section Family

variable {ι : Type*}

/-- Cumulative fraction of the deformation already applied after
the selected patches. It lies in [0,1] even on overlapping cubes. -/
def progress (f : ι → Space → ℝ) (s : Finset ι) (x : Space) : ℝ :=
  1 - ∏ i ∈ s, (1 - f i x)

variable {f : ι → Space → ℝ} {s : Finset ι}

theorem progress_mem (h : ∀ i ∈ s, 0 ≤ f i x ∧ f i x ≤ 1) :
    0 ≤ progress f s x ∧ progress f s x ≤ 1 := by
  have hn : ∀ i ∈ s, 0 ≤ 1 - f i x := fun i hi => sub_nonneg.mpr (h i hi).2
  have hj : (∏ i ∈ s, (1 - f i x)) ≤ ∏ _ ∈ s, (1 : ℝ) :=
    Finset.prod_le_prod₀ hn fun i hi => sub_le_self _ (h i hi).1
  simpa only [progress, Finset.prod_const_one] using
    And.intro (sub_nonneg.mpr hj) (sub_le_self (1 : ℝ) (Finset.prod_nonneg hn))

@[simp] theorem progress_empty (f : ι → Space → ℝ) (x : Space) : progress f ∅ x = 0 := by
  simp [progress]

theorem progress_one {i : ι} (hi : i ∈ s) (hx : f i x = 1) : progress f s x = 1 := by
  rw [progress, Finset.prod_eq_zero hi (by rw [hx, sub_self]), sub_zero]

theorem progress_insert [DecidableEq ι] {i : ι} (hi : i ∉ s) (hx : f i x = 0) :
    progress f (insert i s) x = progress f s x := by
  simp only [progress, Finset.prod_insert hi, hx, sub_zero, one_mul]

theorem progress_contDiff (h : ∀ i ∈ s, ContDiff ℝ 1 (f i)) : ContDiff ℝ 1 (progress f s) :=
  contDiff_const.sub (contDiff_prod (f := fun i y => 1 - f i y)
    fun i hi => contDiff_const.sub (h i hi))

theorem progress_derivative_le (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i))
    (h : ∀ i ∈ s, 0 ≤ f i x ∧ f i x ≤ 1) :
    ‖fderiv ℝ (progress f s) x‖ ≤ ∑ i ∈ s, ‖fderiv ℝ (f i) x‖ := by
  classical
  have hg : ∀ i ∈ s, DifferentiableAt ℝ (fun y => 1 - f i y) x := by
    intro i hi
    exact ((hf i hi).differentiable one_ne_zero x).const_sub _
  unfold progress
  rw [fderiv_const_sub, norm_neg, fderiv_finsetProd (g := fun i y => 1 - f i y) hg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hn : ∀ j ∈ s.erase i, 0 ≤ 1 - f j x :=
    fun j hj => sub_nonneg.mpr (h j (Finset.mem_of_mem_erase hj)).2
  have hb : (∏ j ∈ s.erase i, (1 - f j x)) ≤ ∏ _ ∈ s.erase i, (1 : ℝ) :=
    Finset.prod_le_prod₀ hn fun j hj => sub_le_self _ (h j (Finset.mem_of_mem_erase hj)).1
  rw [norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg hn), fderiv_const_sub, norm_neg]
  exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using hb)

end Family
end UniqueCFT.Observation.Deformation
end
