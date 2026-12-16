module

public import UniqueCFT.Entropy.Loop.Turn.Graph
public import UniqueCFT.Entropy.Loop.Fillet.TangentRay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed positive rotation interval works for every radius. On it
the two endpoints stay fixed while the radius remains comparable to
the original one and decreases. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Real Set Filter
open scoped Topology

variable {R t β δ : ℝ}

theorem incline_range (ht : t ∈ Icc 0 (1/16:ℝ)) :
    incline t ∈ Icc (1/8) (1/4) := by
  unfold incline
  exact ⟨by linarith only [ht.2],by linarith only [ht.1]⟩

theorem denom_pos (hb : β ∈ Icc (1/8) (1/4)) : 0 < 1 - cos β := by
  have hh : β ∈ Ioc 0 (1/2) := ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  have hp := Fillet.axis_angle_pi hh
  apply sub_pos.mpr
  rw [←cos_zero]
  exact strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩ ⟨hh.1.le,hp.le⟩ hh.1

theorem endpoint_pos : 0 < endpoint := by
  have hc := Fillet.axis_angle_cos (show (1/4:ℝ) ∈ Ioc 0 (1/2) by norm_num)
  have hq := mul_le_sin (by norm_num : (0:ℝ) ≤ 1/4)
    (by linarith only [two_le_pi] : (1/4:ℝ) ≤ π/2)
  have hl : 1/2 ≤ (2:ℝ)/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
  exact div_pos (by linarith only [hc,hq,hl]) hc

theorem coeff_zero : coeff 0 = 3/4 := by
  have hc := Fillet.axis_angle_cos (show (1/4:ℝ) ∈ Ioc 0 (1/2) by norm_num)
  have hd := denom_pos (show (1/4:ℝ) ∈ Icc (1/8) (1/4) by norm_num)
  simp only [coeff,incline,mul_zero,sub_zero,zero_add,endpoint]
  field_simp
  ring

theorem coeff_continuous (ht : t ∈ Icc 0 (1/16:ℝ)) : ContinuousAt coeff t := by
  have hp := (denom_pos (incline_range ht)).ne'
  unfold coeff
  exact ContinuousAt.div (by unfold incline; fun_prop) (by unfold incline; fun_prop) hp

theorem coeff_derivative (ht : t ∈ Icc 0 (1/16:ℝ)) :
    HasDerivAt coeff
      ((-(64*cos (t+incline t)) - endpoint*sin (t+incline t) +
        coeff t * (2*sin (incline t))) / (1-cos (incline t))) t := by
  have hd : HasDerivAt incline (-2) t := by
    exact (((hasDerivAt_id' t).const_mul 2).const_sub (1/4)).congr_deriv (by ring)
  have hh : HasDerivAt (fun t => t + incline t) (-1) t :=
    ((hasDerivAt_id' t).add hd).congr_deriv (by norm_num)
  have hn := denom_pos (incline_range ht)
  apply (((hh.sin.const_mul 64).sub (hh.cos.const_mul endpoint)).div
    (hd.cos.const_sub 1) hn.ne').congr_deriv
  simp only [Pi.sub_apply,coeff]
  field_simp
  ring

theorem coeff_down (ht : t ∈ Icc 0 (1/16:ℝ)) (hc : coeff t ∈ Icc (1/2) 1) :
    deriv coeff t ≤ 0 := by
  have hp : t + incline t ∈ Icc 0 (1/2:ℝ) := by
    unfold incline
    constructor <;> linarith only [ht.1,ht.2]
  rw [(coeff_derivative ht).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (denom_pos (incline_range ht)).le
  linarith only [Fillet.cos_lower hp,mul_nonneg endpoint_pos.le (Fillet.angle_sin hp),
    mul_le_of_le_one_right (by linarith only [hc.1] : 0 ≤ coeff t) (sin_le_one (incline t)),hc.2]

theorem exists_range : ∃ δ : ℝ, 0 < δ ∧ ∀ R, 0 < R → Range R δ := by
  have hc := coeff_continuous (show (0:ℝ) ∈ Icc 0 (1/16) by norm_num)
  have hn := hc.eventually (Ioo_mem_nhds (show (1/2:ℝ) < coeff 0 by rw [coeff_zero]; norm_num)
    (show coeff 0 < 1 by rw [coeff_zero]; norm_num))
  obtain ⟨d,hd,ht⟩ := Metric.eventually_nhds_iff.mp hn
  let δ := min (1/16:ℝ) (d/2)
  have hp : 0 < δ := lt_min (by norm_num) (half_pos hd)
  have hu : δ ≤ 1/16 := min_le_left _ _
  have he (t : ℝ) (h : t ∈ Icc 0 δ) : coeff t ∈ Icc (1/2) 1 := by
    apply Ioo_subset_Icc_self (ht ?_)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h.1]
    exact h.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hd))
  refine ⟨δ,hp,fun R hR => ⟨hR,hp,hu,?_,?_⟩⟩
  · intro t h
    rw [radius]
    have hv := he t h
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hv.1 hR.le],
      mul_le_of_le_one_right hR.le hv.2⟩
  intro t h
  have hh : t ∈ Icc 0 (1/16:ℝ) := ⟨h.1,h.2.trans hu⟩
  exact ⟨R * deriv coeff t,
    (coeff_derivative hh).differentiableAt.hasDerivAt.const_mul R,
    mul_nonpos_of_nonneg_of_nonpos hR.le (coeff_down hh (he t h))⟩

theorem Range.times (h : Range R δ) (ht : t ∈ Icc 0 δ) :
    t ∈ Icc 0 (1/16:ℝ) := ⟨ht.1,ht.2.trans h.small⟩

theorem Range.angle (h : Range R δ) (ht : t ∈ Icc 0 δ) : AtAngle (radius R t) t (incline t) := by
  refine ⟨(half_pos h.positive).trans_le (h.scale _ ht).1,ht.1,?_,?_⟩
  · exact (by norm_num : (0:ℝ) < 1/8).trans_le (incline_range (h.times ht)).1
  unfold incline
  linarith only [ht.1]

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
