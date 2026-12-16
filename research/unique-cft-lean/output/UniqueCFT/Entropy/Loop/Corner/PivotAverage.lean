module

public import UniqueCFT.Entropy.Loop.Corner.PivotTip
public import UniqueCFT.Entropy.Loop.TorquePanel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Averaging a fixed-endpoint sweep. The gain is nonnegative for
each placement, and its logarithmic upper bound is sublinear. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open MeasureTheory Real Filter
open scoped Topology

variable {T : ℝ} {b t : ℝ → ℝ}

theorem Fits.frame (h : Fits T b t) (hb : Measurable b) (ht : Measurable t) :
    Panel.Frame 6 T (added T b t) (roof T t) (buffer T b t) := by
  refine ⟨h.window_added hb ht,window_roof T ht,window_buffer T hb ht,h.added_roof,
    roof_buffer T b t,wing T t,slit T t,h.added_wing,fun _ hz => hz.1,
    fun _ hz => hz.1,wing_slit T t,⟨tips T,tips_card T,?_⟩,⟨tips T,tips_card T,?_⟩⟩
  · intro z hz
    obtain ⟨p,hp,hd⟩ := near_tip T z
    have hx := hd.trans (h.wing_bound hz)
    have hy : room T z.re ≤ T := sub_le_self _ (abs_nonneg _)
    refine ⟨p,hp,by linarith only [hx,hy,hz.2.1],fun w hw => ?_⟩
    have ha := h.wing_far hz (w := w) (Or.symm hw)
    linarith only [hx,ha,norm_nonneg (z-w)]
  · intro z hz
    obtain ⟨p,hp,hd⟩ := near_tip T z
    have hx := hd.trans (slit_bound hz)
    exact ⟨p,hp,by linarith only [hx,norm_nonneg (z-p)],
      fun w hw => hd.trans (h.slit_far hz (w := w) hw)⟩

theorem integrable_sample (h : Fits T b t) (hb : Measurable b) (ht : Measurable t)
    (S : Finset Site → ℝ) : Integrable (sample S T b t) law := by
  have g := h.frame hb ht
  have ha := g.region.sdiff g.active
  have hi := ((integrable_sites S g.region).sub (integrable_sites S ha)).add
    ((integrable_sites S (g.outer.sdiff ha)).sub (integrable_sites S (g.outer.sdiff g.region)))
  unfold sample Half.gain
  simpa only [Pi.sub_def,Pi.add_def,sites_sdiff g.outer.bounded ha.bounded,
    sites_sdiff g.region.bounded g.active.bounded,sites_sdiff g.outer.bounded g.region.bounded]
    using hi

theorem integral_sample (h : Fits T b t) (hb : Measurable b) (ht : Measurable t)
    (S : Finset Site → ℝ) :
    (∫ ω, sample S T b t ω ∂law) = Panel.price S (added T b t) (roof T t) (buffer T b t) := by
  have g := h.frame hb ht
  have ha := g.region.sdiff g.active
  have hv := integrable_sites S g.region
  have hi := integrable_sites S ha
  have hj := integrable_sites S (g.outer.sdiff ha)
  have hk := integrable_sites S (g.outer.sdiff g.region)
  rw [Panel.price,average,average,average,average,←integral_sub hv hi,←integral_sub hj hk]
  erw [←integral_add (hv.sub hi) (hj.sub hk)]
  simp only [sample,Half.gain,Pi.sub_apply,sites_sdiff g.outer.bounded ha.bounded,
    sites_sdiff g.region.bounded g.active.bounded,sites_sdiff g.outer.bounded g.region.bounded]

theorem sample_nonneg {S : Finset Site → ℝ} (hw : Half.Weak S) (h : Fits T b t)
    (ω : Circle × ℂ) : 0 ≤ sample S T b t ω := by
  have ha := sites_mono (bounded_roof T t) h.added_roof ω
  have hv := sites_mono (bounded_buffer T b t) (roof_buffer T b t) ω
  simpa only [sample,Finset.sum_empty] using Half.sweep_lower hw (Finset.empty_subset _) ha hv
    (fun _ => 0) (fun _ => 0) (fun _ hi => False.elim (Finset.notMem_empty _ hi))

theorem tendsto_bound (C : ℝ) :
    Tendsto (fun T : ℝ => 4/T * (C * (1+log (2+T)))) atTop (𝓝 0) := by
  have hu : Tendsto (fun T : ℝ => 2+T) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have ha := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hu
  have hb := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hu
  have hc : Tendsto (fun T : ℝ => (2+T)/T) atTop (𝓝 1) := by
    have hd := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    simpa only [zero_add,id_eq] using (hd.add_const 1).congr'
      (f₂ := fun T : ℝ => (2+T)/T) (by
        filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
        simp only [add_div,div_self hT.ne',id_eq])
  have hh := (((ha.add hb).mul hc).const_mul (4*C))
  simp only [zero_add,zero_mul,mul_zero,Function.comp_def,id_eq] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hn : 2 + T ≠ 0 := ne_of_gt (by linarith)
  rw [← add_div,div_mul_div_cancel₀ hn]
  ring

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
