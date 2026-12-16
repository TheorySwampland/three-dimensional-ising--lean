module

public import UniqueCFT.Geometry.Roll.LinearEntry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The smaller quadratic root gives the arrival clock on the
exposed cap. Only the selected part of the swept wing needs a clock. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real Metric

def clock (R κ : ℝ) (z : ℂ) :=
  (z.re-R*κ-√((z.re-R*κ)^2-(1-κ^2)*(‖z‖^2-R^2)))/(1-κ^2)

theorem clock_continuous (R κ : ℝ) : Continuous (clock R κ) := by
  unfold clock
  fun_prop

theorem mark_continuous (R κ : ℝ) : Continuous (Function.uncurry (mark R κ)) := by
  refine Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun p : ℝ × ℝ =>
      (p.1+live R κ p.1*sin p.2,live R κ p.1*cos p.2)) by unfold live; fun_prop)

theorem sector_measurable (κ η : ℝ) : MeasurableSet (sector κ η) :=
  measurableSet_Ioo.inter (measurableSet_lt measurable_const continuous_sin.measurable)

variable {R κ s t h η θ : ℝ} {z : ℂ}

namespace Run

variable (g : Run R κ h)
include g

theorem clock_mark (hs : s ∈ Icc 0 h) (hθ : κ < sin θ) :
    clock R κ (mark R κ s θ) = s := by
  have h₁ : (mark R κ s θ).re - R*κ =
      (1-κ^2)*s+live R κ s*(sin θ-κ) := by
    simp only [mark,live]
    ring
  have h₂ := mark_excess R κ s θ 0
  simp only [Complex.ofReal_zero,dist_zero_right,sub_zero,
    show live R κ 0 = R by simp [live]] at h₂
  have he : ((mark R κ s θ).re - R*κ)^2 - (1-κ^2)*(‖mark R κ s θ‖^2-R^2) =
      (live R κ s*(sin θ-κ))^2 := by rw [h₁,h₂]; ring
  rw [clock,he,sqrt_sq (mul_nonneg (g.pos hs).le (sub_nonneg.mpr hθ.le)),h₁,
    add_sub_cancel_right,mul_div_cancel_left₀ _ (sub_pos.mpr g.slope_sq).ne']

theorem mark_inj (hη : 0 < η) :
    InjOn (Function.uncurry (mark R κ)) (Ioo 0 h ×ˢ sector κ η) := by
  rintro ⟨s,θ⟩ ⟨hs,hθ⟩ ⟨t,φ⟩ ⟨ht,hφ⟩ he
  change mark R κ s θ = mark R κ t φ at he
  have hx : s = t := by
    have hh := congrArg (clock R κ) he
    rwa [g.clock_mark (Ioo_subset_Icc_self hs) ((lt_add_of_pos_right κ hη).trans hθ.2),
      g.clock_mark (Ioo_subset_Icc_self ht) ((lt_add_of_pos_right κ hη).trans hφ.2)] at hh
  subst t
  have hq := congrArg Complex.im he
  have hcos : cos θ = cos φ := mul_left_cancel₀ (g.pos (Ioo_subset_Icc_self hs)).ne' hq
  exact Prod.ext rfl (strictAntiOn_cos.injOn (Ioo_subset_Icc_self hθ.1) (Ioo_subset_Icc_self hφ.1) hcos)

theorem region_measurable (hη : 0 < η) : MeasurableSet (region R κ h η) :=
  (measurableSet_Ioo.prod (sector_measurable κ η)).image_of_continuousOn_injOn
    (mark_continuous R κ).continuousOn (g.mark_inj hη)

theorem marked (hη : 0 < η) (hz : z ∈ region R κ h η) :
    clock R κ z ∈ Ioo 0 h ∧ ‖z - (clock R κ z:ℂ)‖ = live R κ (clock R κ z) ∧
      ∀ t ∈ Icc 0 h, clock R κ z < t → z ∈ swept R κ t := by
  obtain ⟨⟨s,θ⟩,⟨hs,hθ⟩,rfl⟩ := hz
  have hw := (lt_add_of_pos_right κ hη).trans hθ.2
  have hp := Ioo_subset_Icc_self hs
  simp only [Function.uncurry_apply_pair,g.clock_mark hp hw]
  exact ⟨hs,by rw [← dist_eq_norm]; exact g.mark_radius hp θ,
    fun _ ht hst => g.mark_enters hp hw hst ht.2⟩

end Run
end UniqueCFT.Geometry.Roll.Linear
end
