module

public import UniqueCFT.Entropy.Loop.Corner.Profile
public import UniqueCFT.Entropy.Loop.Corner.Line
public import UniqueCFT.Entropy.Loop.Corner.LowerBound
public import UniqueCFT.Entropy.Loop.ForceSample
import Mathlib.Tactic.Linarith

/-! Along the first quarter of the front, the straight part has a
two-sided half-disk test of radius proportional to the height. The
pointwise limit sees the whole untruncated shoulder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real TwoSided Inner.Polygon Metric Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M s β y T : ℝ}

theorem first_point (hy : y ≤ T) (s β : ℝ) :
    Complex.mk (-cap s β T y) (-y) = -point s β y := by
  apply Complex.ext <;> simp [cap,min_eq_left hy,point]

theorem front_subset_left (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (hT : 2*s < T) :
    front (2*T) (cap s β T) ⊆ left s β := by
  rintro w ⟨hw,h⟩
  refine ⟨neg_pos.mp hw.1,lt_of_le_of_lt (neg_le_neg ?_) h⟩
  unfold cap
  rcases le_or_gt (-w.im) T with ht|ht
  · rw [min_eq_left ht]
  rw [min_eq_right ht.le]
  exact shoulder_below hb hs (hT.trans ht) (by linarith only [hs,hT]) ht.le

theorem first_reading_limit (h : StripEntropy S M) (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2))
    (y : ℝ) : Tendsto (fun T => reading S s β T y) atTop
      (𝓝 (rootCost S (left s β) (-point s β y))) := by
  have hn : ∀ᶠ T in atTop, front (2*T) (cap s β T) ⊆ left s β :=
    (eventually_gt_atTop _).mono fun T hT => front_subset_left hs hb hT
  have hu (w : ℂ) (hw : w ∈ left s β) : ∀ᶠ T in atTop, w ∈ front (2*T) (cap s β T) := by
    filter_upwards [eventually_gt_atTop (-w.im)] with T hT
    refine ⟨⟨neg_pos.mpr hw.1,by linarith only [hT,hw.1]⟩,?_⟩
    rw [cap,min_eq_left hT.le]
    exact hw.2
  refine (tendsto_inside h.submod h.site (fun T => measurable_front _ (measurable_cap s β T))
    hn hu (-point s β y)).congr' ?_
  filter_upwards [eventually_ge_atTop y] with T hT
  rw [reading,first_point hT]
  rfl

theorem first_local (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (hy : 4*s < y) (ht : y ≤ T/2)
    {d : ℂ} (hd : ‖d‖ < y/2) :
    d + -point s β y ∈ front (2*T) (cap s β T) ↔ 0 < sin β*d.re - cos β*d.im := by
  have hi := abs_lt.mp ((Complex.abs_im_le_norm d).trans_lt hd)
  have hp : 2*s < y-d.im := by linarith only [hi.2,hy]
  have hq : y-d.im < T := by linarith only [hi.1,ht,hs,hy]
  have hh : y-d.im ∈ Ioo 0 (2*T) := ⟨by linarith,by linarith⟩
  have he : d + -point s β y = Complex.mk (d.re - abscissa s β y) (d.im-y) := by
    apply Complex.ext <;> simp [point,sub_eq_add_neg]
  rw [he]
  change -(d.im-y) ∈ Ioo 0 (2*T) ∧ -cap s β T (-(d.im-y)) < d.re - abscissa s β y ↔ _
  rw [neg_sub, and_iff_right hh, cap,min_eq_left hq.le,← mul_lt_mul_iff_right₀ (acute_sine hb),
    mul_neg,mul_sub,shoulder_eq hb hs hp,shoulder_eq hb hs (by linarith only [hs,hy] : 2*s < y)]
  constructor <;> intro h <;> linarith only [h]

theorem tangent_component (β : ℝ) (w : ℂ) :
    sin β*(rotation (Circle.exp β) w).re - cos β*(rotation (Circle.exp β) w).im = -w.im := by
  simp only [rotation_apply,Circle.coe_exp,Complex.mul_re,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  linarith only [congrArg (fun t : ℝ => t*w.im) (sin_sq_add_cos_sq β)]

theorem first_half (h : StripEntropy S M) (he : ExteriorDecay S) (hs : 0 ≤ s)
    (hb : β ∈ Ioo 0 (π/2)) (hy : 4*s < y) (ht : y ≤ T/2) :
    |reading S s β T y| ≤ pressure S (Step.halfDisk (y/2)) 0 := by
  rw [reading,first_point (by linarith : y ≤ T)]
  apply lower_half_abs h.submod h.site he (measurable_front _ (measurable_cap s β T)) (Circle.exp β)
  · rintro w ⟨hw,hi⟩
    rw [mem_ball,dist_zero_right] at hw
    rw [first_local hs hb hy ht (by rwa [LinearIsometryEquiv.norm_map]),tangent_component]
    exact neg_pos.mpr hi
  rintro w ⟨hw,hi⟩
  rw [mem_ball,dist_zero_right] at hw
  rw [first_local hs hb hy ht (by rwa [LinearIsometryEquiv.norm_map])]
  have hu : rotation (-Circle.exp β) w = -(rotation (Circle.exp β) w) := by
    rw [rotation_apply,rotation_apply,Circle.coe_neg,neg_mul]
  rw [hu,Complex.neg_re,Complex.neg_im,mul_neg,mul_neg]
  have ht' := tangent_component β w
  have hw' : w.im < 0 := hi
  linarith only [ht',hw']

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
