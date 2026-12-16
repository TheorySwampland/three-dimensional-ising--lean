module

public import UniqueCFT.Entropy.Loop.Small
public import UniqueCFT.Selection.Loop.Anchor
public import UniqueCFT.Selection.Loop.Envelope

/-! Fixed-angle comparison with explicit small-time hypotheses. The
two time-integrability requirements are interchangeable on this
physical class. In particular, estimates on angularly tested work
suffice when only almost-everywhere bounds are available. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Real MeasureTheory Filter Set Entropy Entropy.Sweep Geometry

variable {Ω X : Type*} [MeasurableSpace Ω]

/-- Lattice data at a fixed angle β. The only actual graph change is
at the upper contact and only used on the positive-time half-line. -/
structure PhysicalAngle (μ : Measure Ω) (q : ℝ → Ω → SingleWing X) (S : Finset Site → ℝ)
    (β a b c E D J L : ℝ) : Prop where
  angle : ∀ t, ∀ᵐ u ∂μ, (q t u).side.β = β
  aligned : ∀ t, ∀ᵐ u ∂μ, (q t u).Aligned S t c
  anchored : ∀ t, 0 ≤ t → SingleWing.Anchor μ (q t) S a c t E D J L
  ray : ∀ t, t < 0 → ∀ᵐ u ∂μ,
    (q t u).side.ray ≤ |stripCeiling S| / 2 * tan ((q t u).side.β / 2)
  site : ∀ t, t < 0 → ∀ᵐ u ∂μ, ∀ φ ∈ Icc 0 (q t u).side.β, (q t u).side.gap φ ≤ 2 * b
  negative_finite : ∀ t, t < 0 → Integrable (fun u => (q t u).potential) μ
  potential : Measurable (rawPotential μ q)
  work : Measurable (rawWork μ q)

namespace PhysicalAngle

variable {μ : Measure Ω} {q : ℝ → Ω → SingleWing X} {S : Finset Site → ℝ}
    {α β a b c E D J L K U : ℝ}

theorem finite (h : PhysicalAngle μ q S β a b c E D J L) (t : ℝ) :
    Integrable (fun u => (q t u).potential) μ := by
  rcases lt_or_ge t 0 with ht | ht
  · exact h.negative_finite t ht
  exact (h.anchored t ht).average.potential

variable [IsProbabilityMeasure μ]

theorem negative (h : PhysicalAngle μ q S β a b c E D J L) (hs : LogEstimate S b K U)
    (t : ℝ) (ht : t < 0) : rawPotential μ q t ≤ SingleWing.smallBound S b U c := by
  have he := integral_mono_ae (h.finite t) (integrable_const (SingleWing.smallBound S b U c)) (by
    filter_upwards [h.aligned t, h.ray t ht, h.site t ht] with u hu hr hg
    exact hu.negative hs ht.le hr hg)
  rwa [integral_const, probReal_univ, one_smul] at he

theorem lower (h : PhysicalAngle μ q S β a b c E D J L) (hs : LogEstimate S b K U) (t : ℝ) :
    -(SingleWing.intercept S K c + π * K * |t|) ≤ rawPotential μ q t := by
  have he := integral_mono_ae (integrable_const (-(SingleWing.intercept S K c + π * K * |t|)))
    (h.finite t) (by
      filter_upwards [h.aligned t] with u hu
      have hp := mul_nonneg pi_pos.le (mul_nonneg
        (add_pos (q t u).sector.1 (q t u).radius_pos).le (q t u).side.toArcTail.force_nonneg)
      exact (le_add_of_nonneg_right hp).trans (hu.lower hs))
  rwa [integral_const, probReal_univ, one_smul] at he

/-- The normalized work is integrable whenever the raw potential is.
The pointwise work is nonnegative, so no subtraction of divergent
time integrals is necessary. -/
theorem weighted_work (h : PhysicalAngle μ q S β a b c E D J L)
    (hs : LogEstimate S b K U) (hb : β ≤ π / 2) (hα : 0 < α)
    (hp : Weighted α (rawPotential μ q) 0) : Weighted α (rawWork μ q) 0 := by
  have hm := hp.add (weighted_linear hα (SingleWing.intercept S K c) (π * K))
  apply weighted_between hα h.work (weighted_const hα 0 0) (hm.scale π⁻¹)
  · intro t
    simpa using work_nonneg μ q t
  intro t
  have he := integral_mono_of_nonneg (Eventually.of_forall fun u =>
    mul_nonneg pi_pos.le (q t u).work_nonneg)
    ((h.finite t).add (integrable_const (SingleWing.intercept S K c + π * K * |t|))) (by
      filter_upwards [h.aligned t, h.angle t] with u hu hβ
      exact hu.work_le hs (hβ.trans_le hb))
  simp only [Pi.add_def] at he
  rw [integral_const_mul, integral_add (h.finite t) (integrable_const _),
    integral_const, probReal_univ, one_smul] at he
  exact (le_inv_mul_iff₀ pi_pos).mpr he

/-- A weighted work bound and the fixed-angle graph estimate together
give integrability of the signed potential. -/
theorem fixed (h : PhysicalAngle μ q S β a b c E D J L)
    (hs : LogEstimate S b K U) (hc : FixedCost a c E D L) (hα : 0 < α)
    (hw : Weighted α (rawWork μ q) 0) :
    FixedAngle μ q S a c E D J L (SingleWing.smallBound S b U c) α := by
  refine ⟨h.anchored, h.negative hs, h.potential, h.work, ?_, hw⟩
  have hp := hc.radius.trans_le hc.ordered
  have hb : 0 ≤ π * (3 * D * c + E * L) := by
    have he := hc.anchor
    have hd := hc.marginal
    have hl := hc.length
    positivity
  have hlog := log_le_log hc.radius hc.ordered
  have hleft : -max |log a| |log c| ≤ log a :=
    neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))
  have hright : log c ≤ max |log a| |log c| := (le_abs_self _).trans (le_max_right _ _)
  have hlocal := (((straight_prefix hs).weighted hα 0).window hα
    hs.entropy.measurable_straight hs.entropy.straight_nonneg hlog hleft hright).1
  have hu := extend_upper hs.entropy.straight_nonneg (work_nonneg μ q) hlog hb
    (mul_pos (by norm_num : (0 : ℝ) < 12) pi_pos).le (h.negative hs) (fun z hz =>
      (h.anchored z hz).upper hs hc.radius hc.ordered hc.anchor hc.marginal hc.length)
  exact weighted_between hα h.potential (weighted_linear hα _ _)
    (((weighted_const hα _ 0).add (hlocal.scale _)).add (hw.scale _)) (h.lower hs) hu

end PhysicalAngle
end UniqueCFT.Selection.Loop
end
