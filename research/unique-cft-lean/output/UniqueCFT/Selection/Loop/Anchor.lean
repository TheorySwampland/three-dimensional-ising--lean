module

public import UniqueCFT.Entropy.Loop.Anchor
public import UniqueCFT.Selection.Loop.Straight
public import UniqueCFT.Selection.Loop.Upper

/-! The fixed-angle estimate after radius testing and time convolution.
The angle is held fixed inside each application. A family of these
bounds may use almost-everywhere angular integrability. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Entropy Entropy.Sweep Geometry MeasureTheory Real Set Filter

variable {Ω X : Type*} [MeasurableSpace Ω]

def rawPotential (μ : Measure Ω) (q : ℝ → Ω → SingleWing X) (t : ℝ) : ℝ :=
  ∫ u, (q t u).potential ∂μ

def rawWork (μ : Measure Ω) (q : ℝ → Ω → SingleWing X) (t : ℝ) : ℝ :=
  ∫ u, (q t u).work ∂μ

theorem work_nonneg (μ : Measure Ω) (q : ℝ → Ω → SingleWing X) (t : ℝ) :
    0 ≤ rawWork μ q t := integral_nonneg (fun _ => SingleWing.work_nonneg _)

/-- The physical radius interval and the three geometric cost coefficients. -/
structure FixedCost (a c E D L : ℝ) : Prop where
  radius : 0 < a
  ordered : a ≤ c
  anchor : 0 ≤ E
  marginal : 0 ≤ D
  length : 0 ≤ L

/-- Local estimates and time integrability for one fixed-angle table. The polynomial
growth conditions used elsewhere can provide the two weighted integrals
at the single time zero. -/
structure FixedAngle (μ : Measure Ω) (q : ℝ → Ω → SingleWing X) (S : Finset Site → ℝ)
    (a c E D J L N α : ℝ) : Prop where
  anchored : ∀ t, 0 ≤ t → SingleWing.Anchor μ (q t) S a c t E D J L
  negative : ∀ t, t < 0 → rawPotential μ q t ≤ N
  potential : Measurable (rawPotential μ q)
  work : Measurable (rawWork μ q)
  potential_integrable : Weighted α (rawPotential μ q) 0
  work_integrable : Weighted α (rawWork μ q) 0

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ → Ω → SingleWing X}
    {S : Finset Site → ℝ} {b K U a c E D J L N α : ℝ}

def constant (K E J N : ℝ) : ℝ := max N ((J + π * K * log 4) / 2 + π * E)

def coefficient (a c E D L α : ℝ) : ℝ :=
  π * (3 * D * c + E * L) * (log c - log a) * exp (α * max |log a| |log c|)

theorem FixedCost.coefficient_nonneg (h : FixedCost a c E D L) (α : ℝ) :
    0 ≤ coefficient a c E D L α := by
  have hc := h.radius.trans_le h.ordered
  have hl := sub_nonneg.mpr (log_le_log h.radius h.ordered)
  have he := h.anchor
  have hd := h.marginal
  have hn := h.length
  unfold coefficient
  positivity

/-- The single-radius-test estimate (5), with an angle-independent
constant in front of the work and no pointwise straight-slope bound. -/
theorem FixedAngle.upper (h : FixedAngle μ q S a c E D J L N α)
    (hc : FixedCost a c E D L) (hs : LogEstimate S b K U)
    (hα : 0 < α) (t : ℝ) :
    smooth α (rawPotential μ q) t ≤
      constant K E J N + coefficient a c E D L α * smooth α (straightLog S) t +
      12 * π * smooth α (rawWork μ q) t := by
  have hp := hc.radius.trans_le hc.ordered
  have hb : 0 ≤ π * (3 * D * c + E * L) := by
    have he := hc.anchor
    have hd := hc.marginal
    have hl := hc.length
    positivity
  have hw := log_le_log hc.radius hc.ordered
  have hu := extend_upper hs.entropy.straight_nonneg (work_nonneg μ q) hw hb
    (mul_pos (by norm_num : (0 : ℝ) < 12) pi_pos).le h.negative (fun z hz =>
      (h.anchored z hz).upper hs hc.radius hc.ordered hc.anchor hc.marginal hc.length)
  have ha : -max |log a| |log c| ≤ log a :=
    neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))
  have hd : log c ≤ max |log a| |log c| := (le_abs_self _).trans (le_max_right _ _)
  apply (smooth_upper hα hb hw ha hd hs.entropy.measurable_straight hs.entropy.straight_nonneg
    ((straight_prefix hs).weighted hα t) (h.potential_integrable.all hα h.potential t)
    (h.work_integrable.all hα h.work t) hu).trans_eq
  unfold constant coefficient
  ring

end UniqueCFT.Selection.Loop
end
