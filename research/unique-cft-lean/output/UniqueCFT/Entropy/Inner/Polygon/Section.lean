module

public import UniqueCFT.Geometry.Polygon.Extend
public import UniqueCFT.Entropy.Inner.Polygon.Arc
import Mathlib.Tactic.Linarith

/-! The part of a straight sweep coming from an upper circular sector.
For the regular polygon this is genuinely newly observed area. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

/-- Portion of the moving upper cap between angles zero and η. -/
def capSection (r s η : ℝ) := wing r 0 s ∩ {z : ℂ | r * cos η < z.im}

variable {n : ℕ} {r s η l θ : ℝ} {z : ℂ}

theorem window_section (r s η : ℝ) : Window (capSection r s η) :=
  ⟨(window_wing _ _ _).measurable.inter (measurableSet_lt measurable_const Complex.measurable_im),
   (window_wing _ _ _).bounded.subset inter_subset_left⟩

theorem capPoint_above (hr : 0 < r) (hη : η ∈ Icc 0 π) (s : ℝ) (hθ : θ ∈ Ioo 0 π) :
    r * cos η < (capPoint r s θ).im ↔ θ < η := by
  rw [capPoint_im, mul_lt_mul_iff_right₀ hr]
  exact strictAntiOn_cos.lt_iff_gt hη (Ioo_subset_Icc_self hθ)

theorem exists_capPoint (hr : 0 < r) (hη : η ∈ Icc 0 π) (hz : z ∈ capSection r s η) :
    ∃ u ∈ Ico 0 s, ∃ θ ∈ Ioo 0 η, z = capPoint r u θ := by
  obtain ⟨hy,ht,hu⟩ := mem_right_wing.mp hz.1
  have h : z.im ∈ Ioo (-r) r := abs_lt.mp hy
  rw [← cos_image hr] at h
  obtain ⟨t,hθ,he⟩ := h
  have he' : z = capPoint r (capTime r z) t := by
    apply Complex.ext
    · rw [capPoint_re, capTime, ← he, chord_capPoint hr.le (Ioo_subset_Icc_self hθ),
        sub_add_cancel]
    · exact he.symm
  exact ⟨_,⟨ht,hu⟩,t,⟨hθ.1,(capPoint_above hr hη (capTime r z) hθ).mp (by rw [← he']; exact hz.2)⟩,he'⟩

theorem section_subset (hn : 2 ≤ n) (hl : 0 ≤ l) (hr : 0 < r) (hs : 0 ≤ s)
    (hη : η ∈ Icc 0 (turn n)) :
    capSection r s η ⊆ extend (rounded n l r) 0 s \ rounded n l r := by
  intro z hz
  obtain ⟨u,hu,he⟩ := (mem_tube_iff_exists hs).mp hz.1.1
  refine ⟨⟨u,hu,ball_subset (by omega : 0 < n) hl r ?_⟩,?_⟩
  · rwa [mem_ball, dist_zero_right]
  have hh : η ∈ Icc 0 π := ⟨hη.1,hη.2.trans ((turn_half hn).2.trans (half_le_self pi_pos.le))⟩
  obtain ⟨x,hx,t,ht,hz'⟩ := exists_capPoint hr hh hz
  rw [hz']
  exact capPoint_outside hn ⟨ht.1.le,ht.2.le.trans hη.2⟩ hx.1 l r

theorem integral_section (hr : 0 < r) (s : ℝ) (hη : η ∈ Icc 0 π)
    {f : ℂ → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ z, |f z| ≤ b) :
    (∫ z in capSection r s η, f z) =
      ∫ u in Ico 0 s, ∫ θ in Ioo 0 η, r * sin θ * f (capPoint r u θ) := by
  let E := {z : ℂ | r * cos η < z.im}
  have he : MeasurableSet E := measurableSet_lt measurable_const Complex.measurable_im
  have h' (z : ℂ) : |E.indicator f z| ≤ b := by
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]; exact hb z
    · rw [indicator_of_notMem hz, abs_zero]
      exact (abs_nonneg _).trans (hb z)
  rw [capSection, ← setIntegral_indicator he, integral_wing hr s (hf.indicator he) h']
  refine integral_congr_ae (.of_forall fun u => ?_)
  have hu : Ioo 0 η ⊆ Ioo 0 π := Ioo_subset_Ioo_right hη.2
  dsimp only
  refine Eq.trans (b := ∫ t in Ioo 0 π, (Ioo 0 η).indicator
    (fun t => r * sin t * f (capPoint r u t)) t) ?_ ?_
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hiff : capPoint r u t ∈ E ↔ t ∈ Ioo 0 η :=
      (capPoint_above hr hη u ht).trans (and_iff_right ht.1).symm
    by_cases hp : t ∈ Ioo 0 η
    · simp only [indicator_of_mem hp, indicator_of_mem (hiff.mpr hp)]
    · simp only [indicator_of_notMem hp, indicator_of_notMem (mt hiff.mp hp), mul_zero]
  · rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hu]

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
