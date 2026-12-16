module

public import UniqueCFT.Entropy.Inner.Far.Column
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The shoulder and both added disks increase under vertical
sweeping. The finite truncation is measured before any limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set Real Metric MeasureTheory

variable {β p t r s : ℝ}

theorem shifted_measurable (β r p : ℝ) : MeasurableSet (shifted β r p) :=
  (Shoulder.left_measurableSet _ _).preimage (measurable_id.sub measurable_const)

theorem shifted_mono (hβ : β ∈ Ioo 0 π) (hr : r ≤ s) (hp : p ≤ t) :
    shifted β r p ⊆ shifted β s t := by
  have ha : β/2 ∈ Ioo 0 π := ⟨half_pos hβ.1,(half_lt_self hβ.1).trans hβ.2⟩
  intro z hz
  refine (Shoulder.mem_left_iff_support s (z - up t) ha).mpr fun θ hθ => ?_
  have hl := (Shoulder.mem_left_iff_support r (z - up p) ha).mp hz θ hθ
  have hc := cos_nonneg_of_mem_Icc (x := θ)
    ⟨by linarith only [hθ.1,pi_pos], by linarith only [hθ.2,hβ.2]⟩
  simp only [Shoulder.support, up, Complex.sub_re,Complex.sub_im] at hl ⊢
  linarith only [hl,mul_le_mul_of_nonneg_left hp hc,
    mul_le_mul_of_nonneg_left (cos_le_one θ) (sub_nonneg.mpr hr)]

theorem shifted_graph (β r : ℝ) : MeasurableSet {p : ℝ × ℂ | p.2 ∈ shifted β r p.1} := by
  have he : Continuous up :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  exact (Shoulder.left_measurableSet _ _).preimage
    (measurable_snd.sub (he.measurable.comp measurable_fst))

namespace Column

variable (g : Column)

theorem Valid.angle {g : Column} (h : g.Valid) : g.β ∈ Ioo 0 π :=
  ⟨h.aperture.1,by linarith only [h.aperture.2,pi_gt_three]⟩

theorem bump_mono (r : ℝ) (i : Bool) (hp : p ≤ t) : g.bump r p i ⊆ g.bump r t i := by
  let c := fun u : ℝ => Complex.mk (-(g.anchor i)) (g.height r i - 3*g.ρ - u)
  have hd : dist (c p) (c t) = t-p := by
    rw [← sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr hp),dist_eq_norm,Complex.sq_norm,
      Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    simp only [c]
    ring
  intro z hz
  change dist z (c p) < 6*g.ρ+p at hz
  change dist z (c t) < 6*g.ρ+t
  refine (dist_triangle z (c p) (c t)).trans_lt ?_
  linarith only [hd,hz]

theorem Valid.top_mono {g : Column} (h : g.Valid) (r : ℝ) (hp : p ≤ t) :
    g.top r p ⊆ g.top r t :=
  union_subset_union (union_subset_union (shifted_mono h.angle le_rfl hp)
    (g.bump_mono r false hp)) (g.bump_mono r true hp)

theorem top_graph (r : ℝ) : MeasurableSet {p : ℝ × ℂ | p.2 ∈ g.top r p.1} := by
  have hm (i : Bool) : MeasurableSet {p : ℝ × ℂ | p.2 ∈ g.bump r p.1 i} := by
    have he : Continuous (fun p : ℝ × ℂ =>
        Complex.mk (-(g.anchor i)) (g.height r i - 3*g.ρ - p.1)) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk (continuous_const.sub continuous_fst))
    exact measurableSet_lt (continuous_snd.dist he).measurable
      (measurable_const.add measurable_fst)
  exact ((shifted_graph g.β r).union (hm false)).union (hm true)

theorem measurable_top (r p : ℝ) : MeasurableSet (g.top r p) :=
  ((shifted_measurable _ _ _).union measurableSet_ball).union measurableSet_ball

theorem window_box (r : ℝ) : Window (g.box r) := by
  refine ⟨(measurableSet_Ioo.preimage Complex.measurable_re.neg).inter
    (measurableSet_Ioo.preimage Complex.measurable_im),?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨max (3*g.L) (3*g.L') + max g.H (g.H-r/3),?_⟩
  rintro z ⟨hx,hy⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · rw [← abs_neg, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans hx.1.le,hx.2.le.trans (le_max_right _ _)⟩
  · rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans hy.1.le,hy.2.le.trans (le_max_right _ _)⟩

theorem window_U (r : ℝ) : Window (g.U r) :=
  ⟨(((g.window_box r).measurable.inter (g.measurable_top _ _)).diff
    (g.measurable_top _ _)).inter (measurableSet_Ioo.preimage Complex.measurable_re.neg),
    (g.window_box r).bounded.subset fun _ hz => hz.1.1.1⟩

theorem window_D (r : ℝ) : Window (g.D r) :=
  ⟨(g.window_box r).measurable.diff (g.measurable_top _ _),
    (g.window_box r).bounded.subset sdiff_subset⟩

theorem window_P (r : ℝ) : Window (g.P r) :=
  ⟨(g.window_box r).measurable.diff (shifted_measurable _ _ _),
    (g.window_box r).bounded.subset sdiff_subset⟩

namespace Valid

variable {g : Column} (h : g.Valid)
include h

theorem measurable_bottom (r : ℝ) : MeasurableSet (g.bottom r) :=
  measurableSet_le Complex.measurable_im (measurable_const.add (h.floor.comp Complex.measurable_re.neg))

theorem window_B (r : ℝ) : Window (g.B r) :=
  ⟨((g.window_box r).measurable.inter (g.measurable_top _ _)).diff (h.measurable_bottom _),
    (g.window_box r).bounded.subset fun _ hz => hz.1.1⟩

theorem window_V (r : ℝ) : Window (g.V r) :=
  ⟨(g.window_box r).measurable.inter (h.measurable_bottom _),
    (g.window_box r).bounded.subset inter_subset_left⟩

theorem window_history (r p : ℝ) : Window (g.history r p) :=
  (h.window_B r).union ⟨(g.window_U r).measurable.inter (g.measurable_top r p),
    (g.window_U r).bounded.subset inter_subset_left⟩

end Valid
end Column
end UniqueCFT.Entropy.Sweep.Inner.Far
end
