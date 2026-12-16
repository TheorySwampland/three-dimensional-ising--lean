module

public import UniqueCFT.Selection.PotentialExtension
public import UniqueCFT.Selection.PotentialTransportCost
import Mathlib.Tactic.Linarith

/-! Pass the two one-wing comparisons to the final profile and perform
the physical time, label and angle averages. An unequal-angle pressure
need never be defined on the infinite volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped Topology

/-- Two successive changes of the contact angle in a finite window.
The multiplier accounts for the sum of radii and any normalization. -/
structure WingPair where
  first : WingAdvance
  second : WingAdvance
  multiplier : ℝ
  nonneg : 0 ≤ multiplier
  intermediate : first.finalForce = second.initialForce

namespace WingPair

variable (w : WingPair)

/-- Both signed intermediate forces have canceled. -/
def difference := w.multiplier * (w.second.finalForce - w.first.initialForce)

/-- Equal-angle work with each radius multiplier made explicit. -/
def work := w.multiplier *
  (w.first.final.work / w.first.final.β / w.first.final.s +
    w.second.final.work / w.second.final.β / w.second.final.s)

/-- The two isolated, half-angle wedge discrepancies. -/
def wedge := w.multiplier *
  (w.first.wedge / w.first.final.s + w.second.wedge / w.second.final.s)

theorem bound : w.difference ≤ 8 * w.work + w.wedge := by
  have he := add_le_add w.first.force_bound w.second.force_bound
  rw [w.intermediate, WingAdvance.cost, WingAdvance.cost] at he
  have h := mul_le_mul_of_nonneg_left he w.nonneg
  unfold difference work wedge
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- Pass to an arbitrary limiting filter using only the equal-angle
quantities and the *difference* of the two final readings. -/
theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {q : ι → WingPair} {D W E : ℝ}
    (hd : Tendsto (fun i => (q i).difference) l (𝓝 D))
    (hw : Tendsto (fun i => (q i).work) l (𝓝 W))
    (he : Tendsto (fun i => (q i).wedge) l (𝓝 E)) : D ≤ 8 * W + E :=
  le_of_tendsto_of_tendsto' hd ((hw.const_mul 8).add he) (fun i => (q i).bound)

end WingPair

/-- Joint angular and time weighting of one measured physical cost. -/
def workWeight (α p t : ℝ) (f : MotionPoint → ℝ) (z : MotionPoint) : ℝ :=
  workDensity p z.1 * (timeKernel α (z.2.2 - t) * f z)

/-- Read both costs against the same normalized law. -/
def workAverage (α a b p t : ℝ) (f : MotionPoint → ℝ) : ℝ :=
  ∫ z, workWeight α p t f z ∂motionLaw a b

variable {U : ℝ × ℝ → ℝ → ℝ} {α a b p t ε η C : ℝ} {d : ℕ}
  {W E : MotionPoint → ℝ}

/-- Absolute integrability of the half-angle difference follows from
the original physical growth bound. -/
theorem AngularBounds.jump_integrable (h : AngularBounds U a b η C d)
    (hα : 0 < α) (hp : 0 < p) (hε : ε ∈ Ioc 0 η) (t : ℝ) :
    Integrable (workWeight α p t
      (fun z => angleJump (U (logRadii z.2)) (ε * z.1))) (motionLaw a b) := by
  have hi := h.angular_integrable hα hε t (workDensity.integrable hp)
  have hj := h.angular_integrable hα
    (show ε / 2 ∈ Ioc 0 η from ⟨half_pos hε.1, (half_lt_self hε.1).le.trans hε.2⟩) t
    (workDensity.integrable hp)
  refine (hi.sub hj).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, workWeight, angleJump, mul_sub,
    show ε / 2 * z.1 = ε * z.1 / 2 by ring]

/-- Joint averaging of the one-wing bound. Only the final work and
wedge errors need integrable representatives on the measured space. -/
theorem AngularBounds.jump_le (h : AngularBounds U a b η C d)
    (hα : 0 < α) (hp : 0 < p) (hp' : p < 1) (hε : ε ∈ Ioc 0 η)
    (hw : Integrable (workWeight α p t W) (motionLaw a b))
    (he : Integrable (workWeight α p t E) (motionLaw a b))
    (hu : ∀ᵐ z ∂motionLaw a b, angleJump (U (logRadii z.2)) (ε * z.1) ≤ 8 * W z + E z) :
    angularJump α a b p ε U t ≤ 8 * workAverage α a b p t W + workAverage α a b p t E := by
  have hh := integral_mono_ae (h.jump_integrable hα hp hε t)
    ((hw.const_mul 8).add he) (by
      filter_upwards [hu, motionLaw.angle a b] with z hz hz'
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hz (timeKernel_nonneg hα (z.2.2 - t)))
        (workDensity.dominates hp hp' hz'.1.le).1
      simp only [Pi.add_apply, workWeight]
      exact hm.trans_eq (by ring))
  simp only [Pi.add_apply] at hh
  rw [integral_add (hw.const_mul 8) he, integral_const_mul] at hh
  have heq : angularJump α a b p ε U t =
      workAverage α a b p t (fun z => angleJump (U (logRadii z.2)) (ε * z.1)) := by
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    simp only [workWeight, angleJump, mul_div_assoc]
  exact heq.le.trans hh

/-- The exact price in the moving derivative is controlled by the
two equal-angle work terms and the isolated wedge discrepancies. -/
theorem AngularBounds.transport (h : AngularBounds U a b η C d)
    (hα : 0 < α) (hp : 0 < p) (hp' : p ≤ 1 / 2) (hε : ε ∈ Ioc 0 η)
    (hw : Integrable (workWeight α p t W) (motionLaw a b))
    (he : Integrable (workWeight α p t E) (motionLaw a b))
    (hu : ∀ᵐ z ∂motionLaw a b, angleJump (U (logRadii z.2)) (ε * z.1) ≤ 8 * W z + E z) :
    angularPenalty α a b p ε U t ≤ jumpConstant *
      (8 * workAverage α a b p t W + workAverage α a b p t E) :=
  (h.penalty_le hα hp hp' hε t).trans (mul_le_mul_of_nonneg_left
    (h.jump_le hα hp (by linarith only [hp']) hε hw he hu) jumpConstant_pos.le)

end UniqueCFT.Selection
end
