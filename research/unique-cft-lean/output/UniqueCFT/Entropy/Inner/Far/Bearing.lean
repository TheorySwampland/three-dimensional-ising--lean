module

public import UniqueCFT.Entropy.Inner.Far.Frame
public import UniqueCFT.Entropy.Inner.Radial.Symmetry
public import UniqueCFT.Entropy.Inner.Polar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a root outside an arm, rotate the support normal to the
ordinary cap coordinates. Reversing a front arm contributes the
reflected angle, removed by the flip symmetry of the entropy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set Real Metric

variable {m r a p θ β l : ℝ} {z : ℂ}

open MeasureTheory Polygon

variable {S : Finset Site → ℝ} {M : ℝ}

theorem cap_turn (r a θ : ℝ) :
    rotation (Circle.exp a) (capPoint r 0 θ) = capPoint r 0 (θ-a) := by
  apply Complex.ext
  · rw [rotation_along,along,capPoint_re,capPoint_re,capPoint_im,sin_sub]
    ring
  rw [rotation_above,above,capPoint_re,capPoint_im,capPoint_im,cos_sub]
  ring

theorem cap_turn_opposite (r a θ : ℝ) :
    rotation (-Circle.exp a) (capPoint r 0 θ) = capPoint r 0 (π - (a-θ)) := by
  rw [show rotation (-Circle.exp a) (capPoint r 0 θ) =
    -rotation (Circle.exp a) (capPoint r 0 θ) by simp [rotation_apply], cap_turn,
    show θ-a = -(a-θ) by ring]
  apply Complex.ext <;> simp only [capPoint,Complex.neg_re,Complex.neg_im,sin_neg,cos_neg,
    sin_pi_sub,cos_pi_sub] <;> ring

theorem cap_cycle (r θ : ℝ) : capPoint r 0 (θ-2*π) = capPoint r 0 θ := by
  simp only [capPoint, sin_sub_two_pi,cos_sub_two_pi]

theorem cap_exterior (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) (m : ℝ) :
    capPoint r 0 θ ∉ tube r (-(m*r)) 0 := by
  intro hz
  have he := capTime_capPoint hr.le 0 (Ioo_subset_Icc_self hθ)
  unfold capTime at he
  linarith only [hz.2.2,he]

theorem front_reverse (m a r : ℝ) (z : ℂ) :
    rotation (-Circle.exp a) z + 0 ∈ tube r (-(m*r)) 0 ↔ z ∈ front m a r := by
  rw [add_zero,show rotation (-Circle.exp a) z = -rotation (Circle.exp a) z by
    simp [rotation_apply],front,mem_preimage,mem_tube,mem_tube]
  simp only [Complex.neg_im, Complex.neg_re,abs_neg,chord,neg_sq]
  constructor <;> intro h <;> exact ⟨h.1,by linarith only [h.2.2],by linarith only [h.2.1]⟩

theorem cap_not_back (hr : 0 < r) (hθ : θ-a ∈ Ioo 0 π) (m : ℝ) :
    capPoint r 0 θ ∉ back m a r := by
  rw [back,mem_preimage,cap_turn]
  exact cap_exterior hr hθ _

theorem cap_not_front (hr : 0 < r) (hθ : a-θ ∈ Ioo 0 π) (m : ℝ) :
    capPoint r 0 θ ∉ front m a r := by
  rw [← front_reverse,add_zero,cap_turn_opposite]
  exact cap_exterior hr ⟨sub_pos.mpr hθ.2,sub_lt_self _ hθ.1⟩ _

theorem cap_disk (h : StripEntropy S M) (he : ExteriorDecay S) (hr : 0 < r) (θ : ℝ) :
    rootCost S (ball 0 r) (capPoint r 0 θ) = rootMean S r := by
  rw [rootCost_eq_twoSided h.submod h.site he (window_ball _ _)]
  apply TwoSided.pressure_disk h.submod h.site he
  simpa only [dist_zero_right,radiusAt,Complex.ofReal_zero,sub_zero] using radiusAt_capPoint hr 0 θ

theorem back_drop (h : StripEntropy S M) (hr : 0 < r) (hθ : θ-a ∈ Ioo 0 π) (m : ℝ) :
    rootMean S r - rootCost S (back m a r) (capPoint r 0 θ) = capDrop S r m (θ-a) := by
  rw [← rootCost_motion (A := back m a r) (B := tube r (-(m*r)) 0) S (Circle.exp a) 0
      (fun _ => by rw [add_zero]; rfl),
    add_zero,cap_turn,rootCost_tube h.submod h.site hr hθ,capDrop]

theorem front_drop (h : StripEntropy S M) (hf : FlipInvariant S) (hr : 0 < r)
    (hθ : a-θ ∈ Ioo 0 π) (m : ℝ) :
    rootMean S r - rootCost S (front m a r) (capPoint r 0 θ) = capDrop S r m (a-θ) := by
  rw [← rootCost_motion S (-Circle.exp a) 0 (front_reverse m a r),add_zero,cap_turn_opposite,
    rootCost_tube h.submod h.site hr ⟨sub_pos.mpr hθ.2,sub_lt_self _ hθ.1⟩,
    ← capDrop_reflect hf,capDrop]

end UniqueCFT.Entropy.Sweep.Inner.Far
end
