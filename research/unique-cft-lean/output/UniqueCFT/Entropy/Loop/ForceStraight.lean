module

public import UniqueCFT.Entropy.Repair.Contact
public import UniqueCFT.Entropy.Inner.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The isolated shoulder contains every straight back arm. On passing
to the limit this gives a lower bound by the full straight charge,
including its sine Jacobian. Only finite arms require exterior decay. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Filter Real Metric UniqueCFT.Entropy.Sweep.Inner

variable {S : Finset Site → ℝ} {M r v β θ : ℝ}

theorem TwoSided.pressure_front (h : StripEntropy S M) (he : ExteriorDecay S)
    (r : ℝ) (z : ℂ) :
    TwoSided.pressure S (tube r 0 (capTime r z)) z = frontDensity S r z := by
  apply integral_congr_ae
  filter_upwards with a
  apply TwoSided.Represents.score_eq _ h.submod h.site he
  intro i
  rw [mem_sites (window_tube _ _ _).bounded, position_rootSample, add_comm]
  refine ⟨fun hi => ⟨?_,hi⟩, And.right⟩
  rintro rfl
  simp only [map_zero, add_zero, mem_tube, capTime, sub_add_cancel, lt_self_iff_false,
    and_false] at hi

namespace Shoulder

/-- Rotate the incoming cap by half a turn, then place the last
disk at the shoulder. -/
def backArm (r β v : ℝ) : Set ℂ := {w | -w + Complex.mk v (-r) ∈ left r β}

theorem backArm_measurable (r β v : ℝ) : MeasurableSet (backArm r β v) :=
  (left_measurableSet r β).preimage (measurable_id.neg.add measurable_const)

theorem tube_backArm (hr : 0 < r) (hb : 0 < β) (hp : β < π) (hv : 0 ≤ v) :
    tube r 0 v ⊆ backArm r β v := by
  intro w hw
  obtain ⟨x,hx,hw⟩ := (mem_tube_iff_exists hv).mp hw
  have hm : -(w - (x : ℂ)) + diskCenter r ∈ ball (diskCenter r) r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_neg]
    exact hw
  have ht := disk_left hr hb hp hm
  simp only [backArm, left, mem_ofPred_eq, diskCenter,Complex.add_re,Complex.add_im,
    Complex.neg_im, Complex.neg_re,Complex.sub_im, Complex.sub_re,
    Complex.ofReal_im, Complex.ofReal_re, sub_zero] at ht ⊢
  exact ⟨ht.1,by linarith only [ht.2,hx.2]⟩

theorem backArm_point (hr : 0 < r) (hp : β < π) (hθ : θ ∈ Icc 0 β) (v : ℝ) :
    rotation (-1 : Circle) (capPoint r v (π-θ)) + Complex.mk v (-r) =
      -point r β (rise r θ) := by
  rw [point_rise hr.le hp hθ, rotation_apply, Circle.coe_neg, Circle.coe_one, neg_one_mul]
  apply Complex.ext <;> simp only [Geometry.asComplex, capPoint, rise, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, sin_pi_sub, cos_pi_sub] <;> ring

theorem isolated_capDrop (h : StripEntropy S M) (hf : FlipInvariant S)
    (he : ExteriorDecay S) (hr : 0 < r) (hb : 0 < β) (hp : β < π)
    (hθ : θ ∈ Icc 0 β) (hv : 0 ≤ v) :
    capDrop S r v θ ≤ isolated S r β θ := by
  have hθ' : π - θ ∈ Icc 0 π := ⟨by linarith only [hθ.2,hp],by linarith only [hθ.1]⟩
  have hu := TwoSided.pressure_motion (A := backArm r β (v*r)) (B := left r β)
    S (-1) (Complex.mk (v*r) (-r)) (fun w => by
      rw [rotation_apply,Circle.coe_neg,Circle.coe_one,neg_one_mul]; rfl)
    (capPoint r (v*r) (π-θ))
  rw [backArm_point hr hp hθ] at hu
  rw [← capDrop_reflect hf, capDrop, isolated, hu, ← TwoSided.pressure_front h he,
    capTime_capPoint hr.le _ hθ']
  exact sub_le_sub_left (TwoSided.pressure_antitone h.submod h.site
    (window_tube _ _ _).measurable (backArm_measurable _ _ _)
    (tube_backArm hr hb hp (mul_nonneg hv hr.le)) _) _

theorem isolated_fullCharge (h : StripEntropy S M) (hf : FlipInvariant S)
    (he : ExteriorDecay S) (hr : 0 < r) (hb : 0 < β) (hp : β < π)
    (hθ : θ ∈ Ioc 0 β) :
    fullCharge S r θ ≤ r ^ 2 * sin θ * isolated S r β θ := by
  have hp' := hθ.2.trans_lt hp
  apply le_of_tendsto (capCharge_tendsto h.submod h.site hr ⟨hθ.1,hp'⟩)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  exact mul_le_mul_of_nonneg_left (isolated_capDrop h hf he hr hb hp ⟨hθ.1.le,hθ.2⟩ hv)
    (mul_nonneg (sq_nonneg _) (sin_pos_of_pos_of_lt_pi hθ.1 hp').le)

end Shoulder
end UniqueCFT.Entropy.Sweep
end
