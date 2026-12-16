module

public import UniqueCFT.Entropy.Inner.Crown.SweepTop
public import UniqueCFT.Entropy.Inner.Crown.SweepSplit
public import UniqueCFT.Entropy.Inner.Null
import UniqueCFT.Entropy.Inner.Polar

/-! Almost sure distinctness is needed only for the selected roots.
A tie forces the second site to lie on a fixed circle about the
instantaneous right center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Real MeasureTheory UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Geometry.Polygon

variable {n : ℕ} {N b e : ℝ} {g : Layout} {z : ℂ}

theorem continuous_anchor (g : Layout) : Continuous g.anchor := by
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.sub (continuous_id.mul continuous_const)).prodMk
      (continuous_id.mul continuous_const).neg)

theorem Track.area_upper (h : g.Track n N b e) : g.area n b e ⊆ g.upperPart b :=
  h.upper_area (h.body_envelope ⟨h.ordered,le_rfl⟩)

theorem Track.window_area (h : g.Track n N b e) : Window (g.area n b e) :=
  h.area_window (h.body_envelope ⟨h.ordered,le_rfl⟩)

theorem Track.entered (h : g.Track n N b e) (hz : z ∈ g.area n b e) :
    g.atRadius z ∈ Ioo b e ∧ ‖z - g.anchor (g.atRadius z)‖ = g.atRadius z ∧
    ∀ t ∈ Icc b e, g.atRadius z < t → z ∈ g.stadium t := by
  obtain ⟨⟨r,θ⟩,⟨hr,hθ⟩,rfl⟩ := hz
  dsimp only at hr hθ ⊢
  have hp := h.pos (Ioo_subset_Icc_self hr)
  rw [tip_atRadius hp (h.speed_pos hθ)]
  refine ⟨hr,?_,fun t ht hrt => tip_enters hp hrt (h.space ht) (h.speed_pos hθ)⟩
  rw [tip_sub_anchor]
  have hh := radiusAt_capPoint hp 0 θ
  simpa only [radiusAt,Complex.ofReal_zero,sub_zero] using hh

theorem Track.ae_entrance (h : g.Track n N b e) :
    ∀ᵐ ω ∂law, InjOn (fun i => g.atRadius (position ω i)) (sites ω (g.area n b e)) := by
  let E := {p : ℂ × ℂ | ‖p.2 - g.anchor (g.atRadius p.1)‖ = g.atRadius p.1}
  have hm : MeasurableSet E := measurableSet_eq_fun
    (measurable_snd.sub (g.continuous_anchor.measurable.comp
      (g.measurable_atRadius.comp measurable_fst))).norm
    (g.measurable_atRadius.comp measurable_fst)
  have hf (x : ℂ) (hx : x ∈ g.area n b e) (w : ℂ) (hw : w ≠ 0) :
      {a : Circle | (x,rotation a w + x) ∈ E}.Finite := by
    obtain ⟨hr,hh,_⟩ := h.entered hx
    have hn : x - g.anchor (g.atRadius x) ≠ 0 := norm_pos_iff.mp
      ((h.pos (Ioo_subset_Icc_self hr)).trans_eq hh.symm)
    refine (finite_shift_circle hw hn (g.atRadius x)).subset ?_
    intro a ha
    change ‖rotation a w + (x - g.anchor (g.atRadius x))‖ = _
    rw [← add_sub_assoc]
    exact ha
  filter_upwards [ae_distinct_pairs h.window_area hm hf] with ω hω
  intro i hi j hj he
  by_contra hn
  apply hω i hi j (Ne.symm hn)
  change ‖position ω j - g.anchor (g.atRadius (position ω i))‖ = g.atRadius (position ω i)
  dsimp only at he
  rw [he]
  exact (h.entered ((mem_sites h.window_area.bounded).mp hj)).2.1

end UniqueCFT.Geometry.Crown.Layout
end
