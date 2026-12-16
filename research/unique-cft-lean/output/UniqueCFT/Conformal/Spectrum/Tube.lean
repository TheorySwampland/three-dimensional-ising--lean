module

public import UniqueCFT.Conformal.Spectrum.Vacuum

/-! Complex spacetime translations in a frame of three future directions.
A common complex time on the three axes gives the evolution in their sum.
At the real edge the product is an actual GNS translation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open Diamond.Domain Complex

variable {d : ℕ} [NeZero d] (R : WightmanFamily d)
  (a b c : Point d) (ha : a ∈ closedFutureCone d) (hb : b ∈ closedFutureCone d)
  (hc : c ∈ closedFutureCone d)

theorem axis_commute {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (x : space R) :
    (axis R a ha).act z ((axis R b hb).act w x) =
      (axis R b hb).act w ((axis R a ha).act z x) := by
  refine (((axis R b hb).upper x).map ((axis R a ha).act z)
    ((axis R a ha).contract hz)).unique
      ((axis R b hb).upper ((axis R a ha).act z x)) (fun t => ?_) hw
  rw [axis_real]
  exact axis_translation R a ha hz _ _

theorem axis_sum (h : a + b ∈ closedFutureCone d) {z : ℂ} (hz : 0 ≤ z.im) (x : space R) :
    (axis R a ha).act z ((axis R b hb).act z x) = (axis R (a+b) h).act z x := by
  refine ((axis R a ha).product ((axis R b hb).upper x)).unique
    ((axis R (a+b) h).upper x) (fun t => ?_) hz
  rw [axis_real, axis_real, axis_real, smul_add, translation_add,
    ContinuousLinearMap.comp_apply]

variable (time : Point d)

/-- A frame can be used with any time axis, including those different
from the time axis of another local thermal estimate. -/
def frame : Frame (timeGroup R time) where
  first := axis R a ha
  second := axis R b hb
  third := axis R c hc
  time₁ t := axis_preserves R a ha time (z := t) (by simp)
  time₂ t := axis_preserves R b hb time (z := t) (by simp)
  time₃ t := axis_preserves R c hc time (z := t) (by simp)

theorem frame_move (r s t : ℝ) :
    (frame R a b c ha hb hc time).move r s t =
      translation R (r • a + (s • b + t • c)) := by
  simp only [Frame.move, frame, axis_real, translation_add]

variable (ht : time ∈ closedFutureCone d) {h : ℝ}

theorem three_axes (hh : 0 ≤ h) (hsum : a + b + c = h • time)
    {z : ℂ} (hz : 0 ≤ z.im) (x : space R) :
    (axis R a ha).act z ((axis R b hb).act z ((axis R c hc).act z x)) =
      (axis R time ht).act (h*z) x := by
  have hu : UpperBound (fun w => (axis R time ht).act (h*w) x) ‖x‖ := by
    rcases hh.eq_or_lt with he | he
    · subst h
      simp only [ofReal_zero, zero_mul]
      exact ⟨differentiableOn_const _, continuousOn_const,
        fun _ _ => (axis R time ht).contract (by simp) _⟩
    exact ((axis R time ht).upper x).scale he
  refine ((axis R a ha).product ((axis R b hb).product ((axis R c hc).upper x))).unique
    hu (fun t => ?_) hz
  rw [axis_real, axis_real, axis_real, ← ofReal_mul, axis_real, ← ContinuousLinearMap.comp_apply,
    ← translation_add, ← ContinuousLinearMap.comp_apply, ← translation_add, ← smul_add,
    ← smul_add, hsum, smul_smul, mul_comm t]

/-- The three-axis tube needed by the local heat estimate. -/
def tube (hh : 0 ≤ h) (hsum : a + b + c = h • time) :
    Tube (heat R time ht) h where
  first := axis R a ha
  second := axis R b hb
  third := axis R c hc
  diagonal u hu _ x := by
    rw [three_axes R a b c ha hb hc time ht hh hsum (by simpa using hu.le : 0 ≤ (vertical u).im),
      ← axis_vertical]
    simp only [vertical, ofReal_mul, mul_assoc]

theorem tube_orbit_real (hh : 0 ≤ h) (hsum : a + b + c = h • time)
    (x : space R) (r s t u : ℝ) :
    (tube R a b c ha hb hc time ht hh hsum).orbit x r s t u =
      translation R (s • a + (t • b + (u • c + (h*r) • time))) x := by
  simp only [Tube.orbit, tube, axis_real, timeGroup_apply, translation_add,
    ContinuousLinearMap.comp_apply]

end UniqueCFT.GNS.Spectrum
end
