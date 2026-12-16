module

public import UniqueCFT.Conformal.Deformation.WeightDerivative
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Module

/-! Interpolate a local special conformal map by means of the accumulated
cutoff. The center is arbitrary, including the origin for a global move.
The same cutoff is used to interpolate the scalar magnetic factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation Tiling

/-- Geometric and analytic scale conditions for one patch. -/
structure PatchScale (R w B : ℝ) (b c : Point 2) : Prop where
  width : 0 < w
  width_le : w ≤ R
  bound : 1 ≤ B
  first : ‖b‖ * R ≤ 1 / 16
  last : ‖c‖ * R ≤ 1 / 16

/-- Pointwise control, convenient when the common cutoff is smooth on a
neighborhood but only its behavior in the working domain is needed. -/
structure CutoffAt (w B : ℝ) (φ : Point 2 → ℝ) (x : Point 2) : Prop where
  mem : 0 ≤ φ x ∧ φ x ≤ 1
  smooth : ContDiffAt ℝ 1 φ x
  derivative : ‖fderiv ℝ φ x‖ ≤ B / w

/-- Position after the selected fraction of a change from b to c. -/
def patchMap (z b c : Point 2) (φ : Point 2 → ℝ) (x : Point 2) : Point 2 :=
  centeredMap z b x + φ x • (centeredMap z c x - centeredMap z b x)

/-- Magnetic factor at the same stage. -/
def patchWeight (Δ : ℝ) (z b c : Point 2) (φ : Point 2 → ℝ) (x : Point 2) : ℝ :=
  centeredDenom z b x ^ (-Δ) +
    φ x * (centeredDenom z c x ^ (-Δ) - centeredDenom z b x ^ (-Δ))

/-- Common scale for the derivative change and the displacement divided
by the width. -/
def patchCost (R w B : ℝ) (b c : Point 2) : ℝ := 440 * B * R ^ 2 / w * ‖b - c‖

variable {R w B Δ : ℝ} {b c x z : Point 2} {φ ψ : Point 2 → ℝ}

theorem PatchScale.radius_pos (h : PatchScale R w B b c) : 0 < R := h.width.trans_le h.width_le
theorem PatchScale.bound_pos (h : PatchScale R w B b c) : 0 < B := zero_lt_one.trans_le h.bound

theorem PatchScale.cost_nonneg (h : PatchScale R w B b c) : 0 ≤ patchCost R w B b c := by
  have := h.width
  have := h.bound_pos
  unfold patchCost
  positivity

theorem CutoffAt.differentiable (h : CutoffAt w B φ x) : DifferentiableAt ℝ φ x :=
  h.smooth.differentiableAt one_ne_zero

theorem CutoffAt.sub_le (h : CutoffAt w B φ x) (k : CutoffAt w B ψ x) :
    |φ x - ψ x| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith only [h.mem.1, h.mem.2, k.mem.1, k.mem.2]

theorem CutoffAt.zero (hw : 0 < w) (hB : 1 ≤ B) (x : Point 2) :
    CutoffAt w B (fun _ => 0) x := by
  have := zero_lt_one.trans_le hB
  refine ⟨⟨le_rfl, zero_le_one⟩, contDiffAt_const, ?_⟩
  rw [fderiv_const_apply, norm_zero]
  positivity

theorem patchMap_zero (h : φ x = 0) : patchMap z b c φ x = centeredMap z b x := by
  simp [patchMap, h]

theorem patchMap_one (h : φ x = 1) : patchMap z b c φ x = centeredMap z c x := by
  simp [patchMap, h]

theorem patchWeight_zero (h : φ x = 0) :
    patchWeight Δ z b c φ x = centeredDenom z b x ^ (-Δ) := by simp [patchWeight, h]

theorem patchWeight_one (h : φ x = 1) :
    patchWeight Δ z b c φ x = centeredDenom z c x ^ (-Δ) := by simp [patchWeight, h]

theorem patchMap_measurable (z b c : Point 2) (hφ : Measurable φ) :
    Measurable (patchMap z b c φ) := by
  unfold patchMap centeredMap specialMap specialDenom sqLength dotProduct
  fun_prop

theorem patchWeight_measurable (Δ : ℝ) (z b c : Point 2) (hφ : Measurable φ) :
    Measurable (patchWeight Δ z b c φ) := by
  unfold patchWeight centeredDenom specialDenom sqLength dotProduct
  fun_prop

theorem patchMap_contDiffAt (h : PatchScale R w B b c) (hx : ‖x - z‖ ≤ R)
    (hφ : CutoffAt w B φ x) : ContDiffAt ℝ 1 (patchMap z b c φ) x := by
  have hf := centered_contDiffAt_map hx h.first
  exact hf.add (hφ.smooth.smul ((centered_contDiffAt_map hx h.last).sub hf))

theorem patchWeight_contDiffAt (h : PatchScale R w B b c) (hx : ‖x - z‖ ≤ R)
    (hφ : CutoffAt w B φ x) (Δ : ℝ) : ContDiffAt ℝ 1 (patchWeight Δ z b c φ) x := by
  have hf := centered_contDiffAt_weight hx h.first Δ
  exact hf.add (hφ.smooth.mul ((centered_contDiffAt_weight hx h.last Δ).sub hf))

theorem patchMap_sub_le (h : PatchScale R w B b c) (hx : ‖x - z‖ ≤ R)
    (hφ : CutoffAt w B φ x) (hψ : CutoffAt w B ψ x) :
    ‖patchMap z b c φ x - patchMap z b c ψ x‖ ≤ 70 * R ^ 2 * ‖b - c‖ := by
  rw [patchMap, patchMap, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
    Real.norm_eq_abs, norm_sub_rev (centeredMap z c x)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hφ.sub_le hψ)).trans
    (centered_map_sub_le hx h.first h.last)

theorem patchWeight_sub_le (h : PatchScale R w B b c) (hx : ‖x - z‖ ≤ R)
    (hφ : CutoffAt w B φ x) (hψ : CutoffAt w B ψ x) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    |patchWeight Δ z b c φ x - patchWeight Δ z b c ψ x| ≤ 32 * R * ‖b - c‖ := by
  rw [patchWeight, patchWeight, add_sub_add_left_eq_sub, ← sub_mul, abs_mul,
    abs_sub_comm (centeredDenom z c x ^ (-Δ))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hφ.sub_le hψ)).trans
    (centered_weight_sub_le hx h.first h.last hlo hhi)

theorem patchWeight_range (h : PatchScale R w B b c) (hx : ‖x - z‖ ≤ R)
    (hφ : CutoffAt w B φ x) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    0 < patchWeight Δ z b c φ x ∧ patchWeight Δ z b c φ x ≤ 2 := by
  have hf : 0 < centeredDenom z b x ^ (-Δ) := weight_pos hx h.first Δ
  have hg : 0 < centeredDenom z c x ^ (-Δ) := weight_pos hx h.last Δ
  have h1 := centered_weight_le hx h.first hlo hhi
  have h2 := centered_weight_le hx h.last hlo hhi
  unfold patchWeight
  rcases le_total (centeredDenom z b x ^ (-Δ)) (centeredDenom z c x ^ (-Δ)) with ht | ht
  · have hp := sub_nonneg.mpr ht
    constructor <;> linarith only [hf, h2, mul_nonneg hφ.mem.1 hp, mul_le_of_le_one_left hp hφ.mem.2]
  · have hp := sub_nonneg.mpr ht
    constructor <;> linarith only [hg, h1, mul_nonneg hφ.mem.1 hp, mul_le_of_le_one_left hp hφ.mem.2]

end UniqueCFT.Observation.Deformation
end
