module

public import UniqueCFT.Entropy.Loop.TorqueAligned
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the outer half of a terminal ray the sweep Jacobian dominates
half the length of the ray. Thus the chosen panel toll removes the
entire terminal contribution. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux.Arm

open Set MeasureTheory Filter TwoSided
open scoped Topology

variable {S : Finset Site → ℝ} {M q L : ℝ} {f : ℝ → ℝ}
    {U V W X : Set ℝ} {b : Arm}

def diff (b : Arm) (S : Finset Site → ℝ) (f : ℝ → ℝ)
    (U V W X : Set ℝ) (q L y : ℝ) :=
  tracer S f U V b.start q L (b.sign*y) - tracer S f W X b.start q L (b.sign*y)

def full (b : Arm) (S : Finset Site → ℝ) (f : ℝ → ℝ)
    (U V W X : Set ℝ) (y : ℝ) :=
  source S f U V (b.sign*y) - source S f W X (b.sign*y)

theorem Aligned.measurable_diff (h : Aligned b f) (hu : Applies b U V)
    (hv : Applies b W X) (S : Finset Site → ℝ) (q L : ℝ) :
    Measurable (b.diff S f U V W X q L) :=
  ((tracer_measurable S h.measurable hu.active hu.fixed _ _ _).sub
    (tracer_measurable S h.measurable hv.active hv.fixed _ _ _)).comp
      (measurable_const.mul measurable_id')

theorem diff_bound (hm : SiteBound S M)
    (b : Arm) (f : ℝ → ℝ) (U V W X : Set ℝ) (q L y : ℝ) :
    |b.diff S f U V W X q L y| ≤ M+M :=
  (_root_.abs_sub _ _).trans (add_le_add (inside_bound hm _ _) (inside_bound hm _ _))

theorem Aligned.integrable_diff (h : Aligned b f) (hu : Applies b U V)
    (hv : Applies b W X) (hm : SiteBound S M) (q L a d : ℝ) :
    IntegrableOn (b.diff S f U V W X q L) (Ioc a d) :=
  Integrable.of_bound (h.measurable_diff hu hv S q L).aestronglyMeasurable (M+M)
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact diff_bound hm _ _ _ _ _ _ _ _ _)

theorem interval_shift (g : ℝ → ℝ) {a d : ℝ} (had : a ≤ d) (c : ℝ) :
    (∫ y in Ioc (c+a) (c+d), g y) = ∫ s in Ioo a d, g (c+s) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ←intervalIntegral.integral_of_le (add_le_add_right had _),
    ←intervalIntegral.integral_of_le had,intervalIntegral.integral_comp_add_left]

theorem toll_line (b : Arm) (hm : SiteBound S M) (hL : 0 < L) (q : ℝ) :
    IntegrableOn (fun s => s*b.test S L (b.point q s)) (Ioo 0 L) := by
  have hm' : Measurable (b.test S L) :=
    (b.chart.frame L).measurable_pair S b.measurable_time
  have hp : Measurable (b.point q) :=
    b.measured_point.comp (measurable_const.prodMk measurable_id')
  apply Integrable.of_bound (measurable_id'.mul (hm'.comp hp)).aestronglyMeasurable (L*(M+M))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_pos hs.1]
  exact mul_le_mul hs.2.le (Panel.pair_bound hm _ _ _ _ _) (abs_nonneg _) hL.le

theorem Aligned.terminal_bound (h : Aligned b f) (hu : Applies b U V)
    (hv : Applies b W X) (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hq : q ∈ Ioo 0 1) (hL : 0 < L) :
    |∫ y in Ioc (b.start+L/2) (b.start+L), b.diff S f U V W X q L y| ≤
      2 * (b.toll S L q / L) := by
  rw [interval_shift _ (half_le_self hL.le)]
  let F := fun s => s*b.test S L (b.point q s)
  have hi : IntegrableOn F (Ioo 0 L) := b.toll_line hm hL q
  have hn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ F s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s h
    exact mul_nonneg h.1.le ((b.chart.frame L).pair_nonneg hs hm he b.measurable_time _)
  have ht : Ioo (L/2) L ⊆ Ioo 0 L := Ioo_subset_Ioo_left (half_pos hL).le
  have hf : IntegrableOn (fun s => b.diff S f U V W X q L (b.start+s)) (Ioo (L/2) L) :=
    Integrable.of_bound ((h.measurable_diff hu hv S q L).comp
      (measurable_const.add measurable_id')).aestronglyMeasurable (M+M)
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact diff_bound hm _ _ _ _ _ _ _ _ _)
  have hh : (L/2) * |∫ s in Ioo (L/2) L, b.diff S f U V W X q L (b.start+s)| ≤
      b.toll S L q := by
    refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (half_pos hL).le).trans ?_
    rw [←integral_const_mul]
    refine le_trans (integral_mono_ae (hf.abs.const_mul _) (hi.mono_set ht) ?_)
      (setIntegral_mono_set hi hn ht.eventuallySubset)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
    have ht' := h.outer_cost hu hv hs hm he hq
      (show b.start+s ∈ Ioo b.start (b.start+L) from
        ⟨lt_add_of_pos_right _ ((half_pos hL).trans hs'.1),add_lt_add_right hs'.2 _⟩)
    rw [add_sub_cancel_left] at ht'
    exact mul_le_mul hs'.1.le ht' (abs_nonneg _) ((half_pos hL).trans hs'.1).le
  rw [←mul_div_assoc,le_div_iff₀ hL]
  linarith only [hh]

end UniqueCFT.Entropy.Sweep.Flux.Arm
end
