module

public import UniqueCFT.Lattice.FiniteArm.Reserve
public import UniqueCFT.Lattice.Loop.Balance

/-!
# Charging finite secants to a unit-arm mask loss

The loss at unit relative length controls every shorter arm before and
after time smoothing. The reference slope is bounded by a common
constant whenever the retained slope lies within one of the strip term.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real Loop
open UniqueCFT.Entropy.Sweep Inner
open QFTModel.Ising3D

variable {m : ℝ → ℂ → ℝ} {p C e α v η ε δ K D : ℝ} (ν : CriticalState)

/-- Lost mass of one full relative arm. -/
def unitLoss (ν : CriticalState) (m : ℝ → ℂ → ℝ) (t : ℝ) :=
  excess (planeEntropy ν) (exp t) (exp t) - cutArm ν m 1 t

theorem Horizontal.unit_complement (h : Horizontal m e) (t : ℝ) :
    unitLoss ν m t = cutArm ν (fun r z => 1 - m r z) 1 t := by
  have he := armLimit_split (planeStripEntropy ν) (exp_pos t)
    h.valid (h.invariant _ (exp_pos t)) zero_le_one
  rw [one_mul] at he
  rw [unitLoss,← he,cutArm,add_sub_cancel_left]
  rfl

theorem Horizontal.complement (h : Horizontal m e) : Horizontal (fun r z => 1 - m r z) 1 :=
  ⟨h.valid.complement, fun r hr u z => by rw [h.invariant r hr]⟩

theorem Horizontal.loss_weighted (h : Horizontal m e) (hα : 0 < α) (t : ℝ) :
    Weighted α (unitLoss ν m) t := by
  have he : unitLoss ν m = cutArm ν (fun r z => 1 - m r z) 1 :=
    funext (h.unit_complement ν)
  rw [he]
  refine weighted_of_straight ν hα (h.complement.limit_measurable ν zero_le_one) ?_ t
  intro u
  have hl := h.complement.arm ν u
  exact ⟨hl.limit_nonneg zero_le_one,(hl.limit_le zero_le_one).trans_eq (one_mul _)⟩

theorem Horizontal.secant_le (h : Horizontal m e) (hv : 0 < v) (hv' : v ≤ 1) (t : ℝ) :
    latticeSecant ν v t ≤ cutSlope ν m t + unitLoss ν m t / v := by
  have he := excess_le_masked (planeStripEntropy ν) (exp_pos t)
    h.valid (h.invariant _ (exp_pos t)) hv hv'
  unfold latticeSecant cutSlope unitLoss cutArm
  rw [div_le_iff₀ hv, add_mul, div_mul_cancel₀ _ hv.ne', mul_comm _ v]
  exact he

theorem Horizontal.reading_le (h : Horizontal m e) (hα : 0 < α)
    (hv : 0 < v) (hv' : v ≤ 1) (t : ℝ) :
    armReading ν α v t ≤ cutReading ν α m t + smooth α (unitLoss ν m) t / v := by
  have hi := h.slope_weighted ν hα t
  have hj := (h.loss_weighted ν hα t).div_const v
  unfold cutReading armReading smooth
  rw [← integral_div, ← integral_add hi hj]
  refine integral_mono (latticeSecant.weighted ν hα hv t) (hi.add hj) ?_
  intro s
  simpa only [mul_add,mul_div_assoc] using
    mul_le_mul_of_nonneg_left (h.secant_le ν hv hv' (t+s)) (timeKernel_nonneg hα s)

/-- The second polygon estimate, stated in lattice observables. -/
def PolygonLoss (ν : CriticalState) (α p C η δ K : ℝ) : Prop :=
  ∀ ε ∈ Ioc 0 η, ∀ t, smooth α (unitLoss ν (retainedMask p C ε)) t ≤
    K * ε ^ δ * (1 + baseReading ν α p t)

theorem Reserve.base_bounded (hr : Reserve p C η) (hα : 0 < α)
    (he : ε ∈ Ioc 0 η) {t : ℝ} (hx : pairReading ν α t ≤ D)
    (hs : retainedReading ν α p C ε t - pairReading ν α t ≤ 1) :
    baseReading ν α p t ≤ 2 * (D + 1) :=
  (hr.base_le ν hα he t).trans (by linarith only [hx,hs])

/-- Uniform cost on exactly the bounded sequences used in the lift. -/
theorem PolygonLoss.secant (h : PolygonLoss ν α p C η δ K) (hK : 0 ≤ K)
    (hr : Reserve p C η) (hα : 0 < α) (he : ε ∈ Ioc 0 η)
    (hv : v ∈ Ioo (0 : ℝ) 1) {t : ℝ} (hx : pairReading ν α t ≤ D)
    (hs : retainedReading ν α p C ε t - pairReading ν α t ≤ 1) :
    armReading ν α v t - (K * (1 + 2*(D+1))) * ε ^ δ / v ≤ retainedReading ν α p C ε t := by
  have h₁ := (hr.retained he).reading_le ν hα hv.1 hv.2.le t
  have h₂ := h ε he t
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add_right (hr.base_bounded ν hα he hx hs) 1)
    (mul_nonneg hK (Real.rpow_nonneg he.1.le δ))
  rw [mul_right_comm K]
  exact sub_le_iff_le_add.mpr
    (h₁.trans (add_le_add_right (div_le_div_of_nonneg_right (h₂.trans h₃) hv.1.le) _))

end UniqueCFT.Selection.FiniteArm
end
