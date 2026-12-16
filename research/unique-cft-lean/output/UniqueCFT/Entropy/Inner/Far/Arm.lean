module

public import UniqueCFT.Entropy.TubeRegion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Two finite wings based on the same disk. The outgoing wing
is clipped by two extra rotated arms. The shared region remains the
whole disk, including for the first and last directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Metric

def back (m a r : ℝ) := rotation (Circle.exp a) ⁻¹' tube r (-(m*r)) 0

def front (m a r : ℝ) := rotation (Circle.exp a) ⁻¹' tube r 0 (m*r)

def outgoing (m ξ w l r : ℝ) := front m ξ r ∩ front m w r ∩ front m (-l) r

variable {m s t r : ℝ}

private theorem window_turn (r x y a : ℝ) :
    Window (rotation (Circle.exp a) ⁻¹' tube r x y) := by
  have h := window_tube r x y
  refine ⟨h.measurable.preimage (rotation (Circle.exp a)).continuous.measurable,?_⟩
  obtain ⟨B,hB⟩ := h.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨B,fun z hz => ?_⟩
  simpa only [LinearIsometryEquiv.norm_map] using hB (rotation (Circle.exp a) z) hz

theorem window_back (m a r : ℝ) : Window (back m a r) :=
  window_turn _ _ _ _

theorem window_front (m a r : ℝ) : Window (front m a r) :=
  window_turn _ _ _ _

theorem window_outgoing (m ξ w l r : ℝ) : Window (outgoing m ξ w l r) :=
  ((window_front _ _ _).inter (window_front _ _ _)).inter (window_front _ _ _)

private theorem tube_graph {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) (a : ℝ) :
    MeasurableSet {p : ℝ × ℂ | rotation (Circle.exp a) p.2 ∈ tube p.1 (x p.1) (y p.1)} := by
  have hz : Continuous (fun p : ℝ × ℂ => rotation (Circle.exp a) p.2) :=
    (rotation (Circle.exp a)).continuous.comp continuous_snd
  have hr := Complex.continuous_re.comp hz
  have hi := Complex.continuous_im.comp hz
  have hc : Continuous (fun p : ℝ × ℂ => chord p.1 (rotation (Circle.exp a) p.2).im) :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).sub (hi.pow 2))
  exact ((isOpen_lt hi.abs continuous_fst).inter
    ((isOpen_lt ((hx.comp continuous_fst).sub hc) hr).inter
      (isOpen_lt hr ((hy.comp continuous_fst).add hc)))).measurableSet

theorem back_graph (m a : ℝ) : MeasurableSet {p : ℝ × ℂ | p.2 ∈ back m a p.1} :=
  tube_graph (x := fun r => -(m*r)) (y := fun _ => 0)
    (continuous_const.mul continuous_id).neg continuous_const a

theorem front_graph (m a : ℝ) : MeasurableSet {p : ℝ × ℂ | p.2 ∈ front m a p.1} :=
  tube_graph (x := fun _ => 0) (y := fun r => m*r)
    continuous_const (continuous_const.mul continuous_id) a

theorem outgoing_graph (m ξ w l : ℝ) :
    MeasurableSet {p : ℝ × ℂ | p.2 ∈ outgoing m ξ w l p.1} :=
  ((front_graph m ξ).inter (front_graph m w)).inter (front_graph m (-l))

theorem back_mono (hm : 0 ≤ m) (a : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
    back m a s ⊆ back m a t := by
  intro z hz
  obtain ⟨x,hx,hh⟩ := (mem_tube_iff_exists (neg_nonpos.mpr (mul_nonneg hm hs))).mp hz
  exact (mem_tube_iff_exists (neg_nonpos.mpr (mul_nonneg hm (hs.trans ht)))).mpr
    ⟨x,⟨(neg_le_neg (mul_le_mul_of_nonneg_left ht hm)).trans hx.1,hx.2⟩,hh.trans_le ht⟩

theorem front_mono (hm : 0 ≤ m) (a : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
    front m a s ⊆ front m a t := by
  intro z hz
  obtain ⟨x,hx,hh⟩ := (mem_tube_iff_exists (mul_nonneg hm hs)).mp hz
  exact (mem_tube_iff_exists (mul_nonneg hm (hs.trans ht))).mpr
    ⟨x,⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_left ht hm)⟩,hh.trans_le ht⟩

theorem outgoing_mono (hm : 0 ≤ m) (ξ w l : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
    outgoing m ξ w l s ⊆ outgoing m ξ w l t :=
  inter_subset_inter (inter_subset_inter (front_mono hm ξ hs ht)
    (front_mono hm w hs ht)) (front_mono hm (-l) hs ht)

theorem ball_back (hm : 0 ≤ m) (a : ℝ) (hr : 0 ≤ r) :
    ball (0:ℂ) r ⊆ back m a r := by
  intro z hz
  refine (mem_tube_iff_exists (neg_nonpos.mpr (mul_nonneg hm hr))).mpr
    ⟨0,⟨neg_nonpos.mpr (mul_nonneg hm hr),le_rfl⟩,?_⟩
  simpa only [Complex.ofReal_zero,sub_zero,LinearIsometryEquiv.norm_map] using
    (show ‖z‖ < r by simpa only [mem_ball,dist_zero_right] using hz)

theorem ball_front (hm : 0 ≤ m) (a : ℝ) (hr : 0 ≤ r) :
    ball (0:ℂ) r ⊆ front m a r := by
  intro z hz
  refine (mem_tube_iff_exists (mul_nonneg hm hr)).mpr
    ⟨0,⟨le_rfl,mul_nonneg hm hr⟩,?_⟩
  simpa only [Complex.ofReal_zero,sub_zero,LinearIsometryEquiv.norm_map] using
    (show ‖z‖ < r by simpa only [mem_ball,dist_zero_right] using hz)

theorem ball_outgoing (hm : 0 ≤ m) (ξ w l : ℝ) (hr : 0 ≤ r) :
    ball (0:ℂ) r ⊆ outgoing m ξ w l r :=
  subset_inter (subset_inter (ball_front hm ξ hr) (ball_front hm w hr)) (ball_front hm (-l) hr)

theorem back_outgoing (hm : 0 ≤ m) (ξ w l r : ℝ) (hr : 0 ≤ r) :
    back m ξ r ∩ outgoing m ξ w l r = ball 0 r := by
  refine Subset.antisymm ?_ (subset_inter (ball_back hm ξ hr) (ball_outgoing hm ξ w l hr))
  intro z hz
  have hh : rotation (Circle.exp ξ) z ∈ tube r (-(m*r)) 0 ∩ tube r 0 (m*r) :=
    ⟨hz.1,hz.2.1.1⟩
  rw [tube_inter (neg_nonpos.mpr (mul_nonneg hm hr)) (mul_nonneg hm hr),tube_singleton,
    Complex.ofReal_zero,mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map] at hh
  simpa only [mem_ball,dist_zero_right] using hh

end UniqueCFT.Entropy.Sweep.Inner.Far
end
