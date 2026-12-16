module

public import UniqueCFT.Entropy.Loop.Rate

/-! The logarithmic derivative and the two conclusions for lattice
disk entropy. Orientation averaging gives the derivative at every
positive physical radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Real MeasureTheory Set
open scoped Topology Interval

variable {S : Finset Site → ℝ} {b K U : ℝ}

namespace StripEntropy

theorem disk_derivative (h : StripEntropy S b) (t : ℝ) :
    deriv (diskLog S) t = π * (straightLog S t - pairLog S t) := by
  have ht := (h.diskRemainder_deriv (exp_pos t)).comp t (hasDerivAt_exp t)
  change deriv (diskRemainder S ∘ exp) t = _
  rw [ht.deriv]
  unfold straightLog pairLog
  ring

theorem disk_regular (h : StripEntropy S b) (u v : ℝ) :
    AbsolutelyContinuousOnInterval (diskLog S) u v := by
  have he : AbsolutelyContinuousOnInterval exp u v :=
    (contDiff_exp.contDiffOn : ContDiffOn ℝ 1 exp (uIcc u v)).absolutelyContinuousOnInterval
  have hs : MapsTo exp (uIcc u v) (Icc 0 (exp (max u v))) :=
    fun _ ht => ⟨(exp_pos _).le, exp_le_exp.mpr ht.2⟩
  exact ((diskCost_lipschitzOn h.site le_rfl (exp_pos _).le).comp_absolutelyContinuousOnInterval hs he).sub
    (he.const_mul _)

theorem continuous_straight (h : StripEntropy S b) : Continuous (straightLog S) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact continuous_exp.continuousAt.mul
    ((h.contactRate_continuousAt (exp_pos t)).comp continuous_exp.continuousAt)

theorem measurable_straight (h : StripEntropy S b) : Measurable (straightLog S) :=
  h.continuous_straight.measurable

theorem integrable_straight (h : StripEntropy S b) (u v : ℝ) :
    IntervalIntegrable (straightLog S) volume u v := h.continuous_straight.intervalIntegrable u v

end StripEntropy

/-- The lattice inputs to the time estimates. The pair and disk
upper bounds are uniform in logarithmic time. -/
structure LogEstimate (S : Finset Site → ℝ) (b K U : ℝ) : Prop where
  entropy : StripEntropy S b
  constant : 0 ≤ K
  pair : ∀ t, pairLog S t ≤ K
  disk : ∀ t, diskLog S t ≤ U

namespace LogEstimate

theorem rate (h : LogEstimate S b K U) :
    Geometry.DiskRate (diskLog S) (straightLog S) (pairLog S) K :=
  ⟨h.entropy.disk_regular, Filter.Eventually.of_forall h.entropy.disk_derivative,
    h.entropy.straight_nonneg, h.pair⟩

theorem disk_gap (h : LogEstimate S b K U) (t : ℝ)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hu : R ≤ 2 * r) :
    diskLog S (t + log r) - diskLog S (t + log (R + 2 * r)) ≤ π * K * log 4 :=
  h.rate.gap h.constant t hR hr hu

theorem cumulative (h : LogEstimate S b K U) {u v : ℝ} (hv : u ≤ v) :
    π * (∫ z in u..v, straightLog S z) ≤ diskLog S v - diskLog S u + π * K * (v - u) :=
  h.rate.cumulative hv (h.entropy.integrable_straight _ _)

end LogEstimate
end UniqueCFT.Entropy.Sweep
end
