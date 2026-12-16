module

public import UniqueCFT.Lattice.Loop.Partial
public import UniqueCFT.Selection.PotentialCombine
public import UniqueCFT.Selection.PotentialPenalty
import Mathlib.Tactic.Linarith

/-! Pay for moving the angular cutoff with a fraction of the two
nonnegative terms in the fixed-aperture estimate. The same first
variation inputs provide the partial bounds for radius testing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Filter Set Real
open QFTModel.Ising3D

/-- Equal-angle work and the weighted small-angle remainder. -/
structure PressureEstimate (ν : CriticalState) (P : AngularProfile)
    (C r : ℝ) (W : ℝ → MotionPoint → ℝ) (H : ℝ → ℝ → ℝ) where
  exponent : P.p ≤ 1 / 2
  decay : 0 < r
  measurable : ∀ ε ∈ Ioc 0 P.η, Measurable (W ε)
  nonneg : ∀ ε ∈ Ioc 0 P.η, ∀ᵐ z ∂motionLaw P.a P.b, 0 ≤ W ε z
  finite : ∀ ε ∈ Ioc 0 P.η, ∃ t,
    Integrable (workWeight P.α P.p t (W ε)) (motionLaw P.a P.b)
  cap : ∀ ε ∈ Ioc 0 P.η, ∀ t, 0 ≤ H ε t
  firstError : ℝ
  angleError : ℝ
  first_nonneg : 0 ≤ firstError
  angle_nonneg : 0 ≤ angleError
  firstWork : ℝ
  firstCap : ℝ
  priceWork : ℝ
  priceCap : ℝ
  gain : ℝ
  positive : 0 < gain
  speed_work : gain + P.v * priceWork ≤ firstWork
  speed_cap : gain + P.v * priceCap ≤ firstCap
  pressure : ∀ ε ∈ Ioc 0 P.η, ∀ t, ∃ w : RadiusPressure ν P C firstError r ε t,
    firstWork * workAverage P.α P.a P.b P.p t (W ε) + firstCap * P.p * H ε t ≤ w.remainder
  price : ∀ ε ∈ Ioc 0 P.η, ∀ t, P.penalty ε t ≤
    priceWork * workAverage P.α P.a P.b P.p t (W ε) + priceCap * P.p * H ε t +
      angleError * ε ^ r * (1 + armReading ν P.α 1 t)

variable {ν : CriticalState} {P : AngularProfile} {C r : ℝ}
  {W : ℝ → MotionPoint → ℝ} {H : ℝ → ℝ → ℝ}

/-- The retained dissipation, with the factor p charged to the small-angle term. -/
def pressureResidual (P : AngularProfile) (W : ℝ → MotionPoint → ℝ)
    (H : ℝ → ℝ → ℝ) (ε t : ℝ) :=
  workAverage P.α P.a P.b P.p t (W ε) + P.p * H ε t

namespace PressureEstimate

variable (h : PressureEstimate ν P C r W H)

/-- Total coefficient of the remaining finite-arm error. -/
def totalError := 2 * h.firstError + P.v * h.angleError

theorem totalError_nonneg : 0 ≤ h.totalError :=
  add_nonneg (mul_nonneg (by norm_num) h.first_nonneg) (mul_nonneg P.speed.le h.angle_nonneg)

include h in
theorem work_nonneg {ε : ℝ} (hε : ε ∈ Ioc 0 P.η) (t : ℝ) :
    0 ≤ workAverage P.α P.a P.b P.p t (W ε) :=
  workAverage.nonneg P.density.pos (h.exponent.trans_lt (by norm_num)) P.kernel (h.nonneg _ hε) t

include h in
theorem residual_nonneg (ε : ℝ) (hε : ε ∈ Ioc 0 P.η) (t : ℝ) :
    0 ≤ pressureResidual P W H ε t :=
  add_nonneg (h.work_nonneg hε t) (mul_nonneg P.density.pos.le (h.cap _ hε t))

include h in
theorem part : WorkPart P (pressureResidual P W H) (fun i => W (P.scale i)) := by
  refine ⟨Eventually.of_forall fun i => h.measurable _ (P.admissible i),
    Eventually.of_forall fun i => h.nonneg _ (P.admissible i),
    Eventually.of_forall fun i => h.finite _ (P.admissible i), ?_⟩
  exact Eventually.of_forall fun i => Eventually.of_forall fun t =>
    le_add_of_nonneg_right (mul_nonneg P.density.pos.le (h.cap _ (P.admissible i) t))

theorem partials :
    PartialTransport P (retainedReading ν P.α P.p C)
      (pairReading ν P.α) (armReading ν P.α 1) h.firstError r :=
  RadiusPressure.partials h.first_nonneg h.decay fun ε hε t =>
    (h.pressure ε hε t).nonempty

/-- The lattice directional inequality follows by paying the angular
price from the saved terms. The critical-plane strip estimate was used
to integrate the partial derivatives in `RadiusPressure.stationary`. -/
theorem derivative (hr : Reserve P.p C P.η) :
    LatticeDerivative ν P C (pressureResidual P W H) h.totalError h.gain r := by
  intro ε hε t
  obtain ⟨w, hw⟩ := h.pressure ε hε t
  have hs := w.stationary hr hε
  have hp := mul_le_mul_of_nonneg_left (h.price ε hε t) P.speed.le
  have hw' := mul_le_mul_of_nonneg_right h.speed_work (h.work_nonneg hε t)
  have hh := mul_le_mul_of_nonneg_right h.speed_cap (mul_nonneg P.density.pos.le (h.cap ε hε t))
  unfold pressureResidual totalError
  unfold partialError at hs
  linarith only [hs, hp, hw', hh, hw]

end PressureEstimate
end UniqueCFT.Selection.FiniteArm
end
