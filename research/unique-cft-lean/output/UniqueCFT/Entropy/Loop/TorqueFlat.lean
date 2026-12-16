module

public import UniqueCFT.Entropy.Loop.TorqueInside
public import UniqueCFT.Entropy.Loop.TorqueBracket
public import UniqueCFT.Entropy.Loop.ForceHalfDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A straight patch gives a half-disk estimate on the two one-sided
limits and on their average. The conditioning outside the patch is
unrestricted. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set Real MeasureTheory Filter TwoSided

variable {S : Finset Site → ℝ} {K M m r : ℝ} {A B : Set ℂ} {z : ℂ}

def Step.rate (K r : ℝ) := K * (1 + log (2+r)) / (1+r)^2

def Flux.Straight (A : Set ℂ) (z : ℂ) (m r : ℝ) : Prop :=
  ∀ w : ℂ, ‖w-z‖ < r → (w ∈ A ↔ m*(w.im-z.im) < w.re-z.re)

theorem TwoSided.inside_le_half (hs : Submodular S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (hh : Step.HalfBound S K) (ha : MeasurableSet A)
    (hr : 0 < r) (b : Circle) (hp : ∀ w ∈ Step.halfDisk r, rotation b w + z ∈ A) :
    inside S A z ≤ Step.rate K r := by
  let C := (fun w => rotation b w + z) ⁻¹' A
  have hc : MeasurableSet C := ha.preimage ((rotation b).continuous.measurable.add measurable_const)
  have h := inside_motion (A := C) (B := A) S b z (fun _ => Iff.rfl) 0
  rw [map_zero,zero_add] at h
  have hw := Step.window_halfDisk r
  rw [h]
  apply (inside_antitone hs hm hw.measurable hc (fun w hw' => hp w hw') 0).trans
  rw [inside_finite hs hm hw, ←finite_pressure hs hm he hw]
  exact hh r hr

namespace Flux

theorem horizontal_turn {w : ℂ} (m : ℝ) (hw : w.im < 0) :
    m*(rotation (direction (Complex.mk m 1)) w).im <
      (rotation (direction (Complex.mk m 1)) w).re := by
  let v := Complex.mk m 1
  let b := direction v
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr fun h => one_ne_zero (congrArg Complex.im h)
  have he : (‖v‖ : ℂ) * rotation b w = v*w := by
    rw [rotation_apply,←mul_assoc,norm_mul_direction]
  have hi := congrArg Complex.im he
  have hr := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,sub_zero] at hi hr
  change ‖v‖*(rotation b w).im = m*w.im+1*w.re at hi
  change ‖v‖*(rotation b w).re = m*w.re-1*w.im at hr
  change m*(rotation b w).im < (rotation b w).re
  apply lt_of_mul_lt_mul_left _ hv.le
  linarith only [hr,congrArg (fun u : ℝ => m*u) hi,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m) hw.le,hw]

theorem Straight.both (hf : Straight A z m r) (hs : Submodular S)
    (hm : SiteBound S M) (he : ExteriorDecay S) (hh : Step.HalfBound S K)
    (ha : MeasurableSet A) (hr : 0 < r) :
    inside S A z ≤ Step.rate K r ∧ inside S Aᶜ z ≤ Step.rate K r := by
  let b := direction (Complex.mk m 1)
  have hp (a : Circle) (w : ℂ) (hw : w ∈ Step.halfDisk r) :
      rotation a w + z ∈ A ↔ m*(rotation a w).im < (rotation a w).re := by
    have h := Metric.mem_ball.mp hw.1
    rw [dist_zero_right] at h
    rw [hf _ (by rw [add_sub_cancel_right,LinearIsometryEquiv.norm_map]; exact h)]
    simp only [Complex.add_im,Complex.add_re,add_sub_cancel_right]
  constructor
  · exact inside_le_half hs hm he hh ha hr b fun w hw =>
      (hp b w hw).mpr (horizontal_turn m hw.2)
  apply inside_le_half hs hm he hh ha.compl hr (-b)
  intro w hw
  rw [mem_compl_iff,hp _ w hw]
  have hn : rotation (-b) w = -rotation b w := by rw [rotation_apply,rotation_apply,
    Circle.coe_neg,neg_mul]
  rw [hn,Complex.neg_im,Complex.neg_re,mul_neg,neg_lt_neg_iff]
  exact (horizontal_turn m hw.2).not_gt

theorem Straight.inside_bound (hf : Straight A z m r) (hs : Submodular S)
    (hm : SiteBound S M) (he : ExteriorDecay S) (hh : Step.HalfBound S K)
    (ha : MeasurableSet A) (hr : 0 < r) : |inside S A z| ≤ Step.rate K r := by
  obtain ⟨h₁,h₂⟩ := hf.both hs hm he hh ha hr
  exact abs_le.mpr ⟨by linarith only [h₂,inside_opposite hs hm he ha z],h₁⟩

theorem Straight.pressure_bound (hf : Straight A z m r) (hs : Submodular S)
    (hm : SiteBound S M) (he : ExteriorDecay S) (hh : Step.HalfBound S K)
    (ha : MeasurableSet A) (hr : 0 < r) : |pressure S A z| ≤ Step.rate K r := by
  obtain ⟨h₁,h₂⟩ := hf.both hs hm he hh ha hr
  have h := pressure_le_inside hs hm he ha.compl z
  rw [pressure_compl] at h
  exact abs_le.mpr ⟨neg_le.mp (h.trans h₂),(pressure_le_inside hs hm he ha z).trans h₁⟩

end Flux
end UniqueCFT.Entropy.Sweep
end
