module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A radial change of coordinates for a vanishing local slope

For each positive error choose the radius where that error bounds
the slope. The infimum of the corresponding affine majorants is
monotone. Its quotient by the radius is antitone. No regularity of
the chosen radii as a function of the error is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Set

structure Radii where
  value : Ioi (0 : ℝ) → ℝ
  pos : ∀ e, 0 < value e

namespace Radii

variable (d : Radii) {r s : ℝ}

def scale (r : ℝ) := ⨅ e : Ioi (0 : ℝ), e.val + r / d.value e

theorem scale_nonneg (hr : 0 ≤ r) : 0 ≤ d.scale r := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨1,one_pos⟩
  exact le_ciInf fun e => add_nonneg e.property.le (div_nonneg hr (d.pos e).le)

theorem scale_le (hr : 0 ≤ r) (e : Ioi (0 : ℝ)) :
    d.scale r ≤ e.val + r / d.value e :=
  ciInf_le ⟨0,forall_mem_range.mpr fun i =>
    add_nonneg i.property.le (div_nonneg hr (d.pos i).le)⟩ e

theorem scale_mono (hs : 0 ≤ s) (hle : s ≤ r) : d.scale s ≤ d.scale r := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨1,one_pos⟩
  exact le_ciInf fun e => (d.scale_le hs e).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right hle (d.pos e).le))

theorem cross (hs : 0 ≤ s) (hle : s ≤ r) : d.scale r * s ≤ d.scale s * r := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨1,one_pos⟩
  rcases (hs.trans hle).eq_or_lt with hr|hr
  · subst r
    simp only [hs.antisymm hle,le_refl]
  rw [← div_le_iff₀ hr]
  refine le_ciInf fun e => (div_le_iff₀ hr).mpr ?_
  have ht := mul_le_mul_of_nonneg_right (d.scale_le hr.le e) hs
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht,mul_le_mul_of_nonneg_left hle e.property.le]

theorem small {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → r < δ → d.scale r ≤ ε := by
  let e : Ioi (0:ℝ) := ⟨ε/2,half_pos he⟩
  refine ⟨ε/2 * d.value e,mul_pos (half_pos he) (d.pos e),fun r hr hδ => ?_⟩
  have h := (div_lt_iff₀ (d.pos e)).mpr hδ
  refine (d.scale_le hr e).trans ?_
  change ε/2 + r / d.value e ≤ ε
  linarith only [h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def compress (q x : E) : E := d.scale ‖x-q‖ • (x-q)

private theorem radial {x y : E} (h : ‖y‖ ≤ ‖x‖) :
    let u := d.scale ‖x‖ • x - d.scale ‖y‖ • y
    d.scale ‖x‖ * ‖x-y‖ ≤ 2 * ‖u‖ ∧ ‖u‖ ≤ 2 * d.scale ‖x‖ * ‖x-y‖ := by
  let a := d.scale ‖x‖
  let b := d.scale ‖y‖
  let u := a • x - b • y
  have ha : 0 ≤ a := d.scale_nonneg (norm_nonneg _)
  have hb : 0 ≤ b := d.scale_nonneg (norm_nonneg _)
  have hba : b ≤ a := d.scale_mono (norm_nonneg _) h
  have hlo : a * ‖x‖ - b * ‖y‖ ≤ ‖u‖ := by
    simpa only [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] using
      norm_sub_norm_le (a • x) (b • y)
  have hu : u = a • (x-y) + (a-b) • y := by
    rw [smul_sub,sub_smul,sub_add_sub_cancel]
  have h₀ : ‖(a-b) • y‖ = (a-b)*‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hba)]
  have h₁ : ‖a • (x-y)‖ = a * ‖x-y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  constructor
  · have hh := norm_sub_le u ((a-b) • y)
    rw [show u - (a-b) • y = a • (x-y) from sub_eq_of_eq_add hu,h₁,h₀] at hh
    change a * ‖x-y‖ ≤ 2 * ‖u‖
    linarith only [hh,hlo,mul_le_mul_of_nonneg_left h ha]
  have hh : ‖u‖ ≤ ‖a • (x-y)‖ + ‖(a-b) • y‖ := hu ▸ norm_add_le _ _
  rw [h₀,h₁] at hh
  have hc : a*‖y‖ ≤ b*‖x‖ := d.cross (norm_nonneg _) h
  change ‖u‖ ≤ 2 * a * ‖x-y‖
  linarith only [hh,hc,mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) hb,
    mul_le_mul_of_nonneg_right hba (norm_nonneg (x-y))]

theorem bounds (q x y : E) :
    let a := d.scale (max (dist x q) (dist y q))
    a * dist x y ≤ 2 * dist (d.compress q x) (d.compress q y) ∧
      dist (d.compress q x) (d.compress q y) ≤ 2 * a * dist x y := by
  simp only [dist_eq_norm,compress]
  rcases le_total ‖y-q‖ ‖x-q‖ with h|h
  · rw [max_eq_left h]
    simpa only [sub_sub_sub_cancel_right] using d.radial h
  rw [max_eq_right h,norm_sub_rev x y,norm_sub_rev (d.scale _ • _) (d.scale _ • _)]
  simpa only [sub_sub_sub_cancel_right] using d.radial h

end Radii
end UniqueCFT.Rigidity
end
