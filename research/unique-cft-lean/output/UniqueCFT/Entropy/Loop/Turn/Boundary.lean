module

public import UniqueCFT.Entropy.Loop.Turn.Base
public import UniqueCFT.Entropy.Loop.Turn.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fixed endpoints imply a tapered upper bound on the active panel.
The bound is uniform in the absolute radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Set Real MeasureTheory Panel

variable {R δ t x : ℝ} {z : ℂ}

theorem roof_nonneg (h : Range R δ) (ht : t ∈ Icc 0 δ) (hx : 0 ≤ x) : 0 ≤ roof R t x := by
  have ha := h.angle ht
  have hp := (component_graph ha hx).1 0 (left_mem_Icc.mpr ha.beta.1.le)
  rw [component_eq,add_zero,cos_zero,mul_one] at hp
  have hc := ha.cos_add (left_mem_Icc.mpr ha.beta.1.le)
  have hs := (ha.sine_le (left_mem_Icc.mpr ha.beta.1.le)).1
  rw [add_zero] at hc hs
  unfold roof
  apply nonneg_of_mul_nonneg_right _ hc
  linarith only [hp,mul_nonneg hs hx]

namespace Range
variable (h : Range R δ)
include h

theorem at_far (ht : t ∈ Icc 0 δ) : roof R t (64*R) = R * endpoint := by
  have ha := h.angle ht
  have hc := ha.cos_add (right_mem_Icc.mpr ha.beta.1.le)
  have hs := (ha.sine_le (left_mem_Icc.mpr ha.beta.1.le)).1
  rw [add_zero] at hs
  have hj : joinX (radius R t) t (incline t) < 64*R := by
    unfold joinX
    exact (mul_le_of_le_one_right ha.1.le ((sub_le_self _ hs).trans (sin_le_one _))).trans_lt
      (by linarith only [(h.scale t ht).2,h.positive])
  have hd : radius R t * (1-cos (incline t)) =
      R * (64*sin (t+incline t) - endpoint*cos (t+incline t)) := by
    rw [radius,coeff,mul_assoc,div_mul_cancel₀ _ (denom_pos (incline_range (h.times ht))).ne']
  rw [roof,graph,ite_eq_right hj.not_ge,line,hd,div_eq_iff hc.ne']
  ring

theorem width_bound (ht : t ∈ Icc 0 δ) (hx : 0 ≤ x) :
    roof R t x ≤ x/2 := by
  have ha := h.angle ht
  obtain ⟨θ,hθ,he⟩ := (component_graph ha hx).2
  rw [component_eq] at he
  unfold roof
  apply le_of_mul_le_mul_left _ (ha.cos_add hθ)
  linarith only [he,mul_le_mul_of_nonneg_right (ha.sine_le hθ).2 hx,
    mul_le_of_le_one_right ha.1.le (cos_le_one θ)]

theorem taper (hz : z ∈ shell R δ) :
    0 < (panel h.positive).x z ∧ (panel h.positive).x z < 64*R ∧
    0 < (panel h.positive).y z ∧
    (panel h.positive).y z < (panel h.positive).scale (64*R) z := by
  let x := along z
  have hx : x ∈ Ioo 0 (64*R) := hz.1
  have hw : down z ∈ Ioo (roof R 0 x) (roof R δ x) := hz.2
  change 0 < x ∧ x < 64*R ∧ 0 < down z - base R x ∧
    down z - base R x < min x (64*R-x)
  rw [base_eq R hx.1.le]
  refine ⟨hx.1,hx.2,sub_pos.mpr hw.1,lt_min ?_ ?_⟩
  · linarith only [hx.1,hw.2,h.width_bound (right_mem_Icc.mpr h.width.le) hx.1.le,
      roof_nonneg h (left_mem_Icc.mpr h.width.le) hx.1.le]
  have ha := (h.angle (left_mem_Icc.mpr h.width.le)).graph_slope hx.1.le hx.2.le
  have hb := (h.angle (right_mem_Icc.mpr h.width.le)).graph_slope hx.1.le hx.2.le
  change 0 ≤ roof R 0 (64*R) - roof R 0 x ∧ roof R 0 (64*R) - roof R 0 x ≤ _ at ha
  change 0 ≤ roof R δ (64*R) - roof R δ x ∧ roof R δ (64*R) - roof R δ x ≤ _ at hb
  rw [h.at_far (left_mem_Icc.mpr h.width.le)] at ha
  rw [h.at_far (right_mem_Icc.mpr h.width.le)] at hb
  linarith only [hx.2,hw.2,ha.2,hb.1]

theorem shell_window : Window (shell R δ) := by
  let c := panel h.positive
  have hu : shell R δ ⊆ c.doubleStage (64*R) := by
    intro z hz
    obtain ⟨ha,hb,hc,hd⟩ := h.taper hz
    exact ⟨ha,hb,hc,by linarith only [hc,hd]⟩
  refine ⟨?_,(c.double_stage_window _).bounded.subset hu⟩
  exact (along_measurable measurableSet_Ioo).inter
    ((measurableSet_lt ((roof_section R 0).comp along_measurable) down_measurable).inter
      (measurableSet_lt down_measurable ((roof_section R δ).comp along_measurable)))

theorem frame :
    Frame (Chart.aperture 2) (64*R) (shell R δ)
      ((panel h.positive).doubleStage (64*R)) ((panel h.positive).doubleRoom (64*R)) :=
  (panel h.positive).double _ h.shell_window (fun _ hz => h.taper hz)

end Range
end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
