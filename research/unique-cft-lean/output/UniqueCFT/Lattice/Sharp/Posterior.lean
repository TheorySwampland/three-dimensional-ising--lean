module

public import UniqueCFT.Lattice.Transfer.Posterior
public import UniqueCFT.Lattice.ExternalField.BandCost
public import UniqueCFT.Lattice.Observation.Grid
public import UniqueCFT.Observation.FiniteDifference.Covariance
import UniqueCFT.Lattice.Observation.Pinned

/-!
# A noisy volume band separates arbitrary bounded spin tests

Cost is measured on the posterior field itself. Observations anywhere
else are allowed, since changing the field off the open band cannot
alter its log cross ratio.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open scoped Classical RealInnerProductSpace
open MeasureTheory ProbabilityTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Mixing UniqueCFT.Observation
open IsingI.Harnack (coupling)

variable {D : Finset Site} {o : Site} {r R : ℕ} {A H : Finset ↥D}
  {L : ℝ} {u v : (↥D → Bool) → ℝ}

theorem measurable_cost (D : Finset Site) (o : Site) (r R : ℕ) :
    Measurable (bandCost D o r R) := by
  let W := fun g => blockWeight (coupling (graph D)) g (surface D o r) (surface D o R)
  have hm (a b) : Measurable fun g => W g a b := by
    refine Finset.measurable_fun_sum _ fun σ _ => ?_
    split
    · exact Erasure.measurable_mass _ (fun i => measurable_pi_apply i) σ
    · exact measurable_const
  exact (((hm ⊥ ⊥).mul (hm ⊤ ⊤)).div ((hm ⊥ ⊤).mul (hm ⊤ ⊥))).log

private theorem exp_cost_le {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ L) :
    Real.exp t ≤ 1 + Real.exp L * t := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
  linarith only [he, mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) ht]

/-- The posterior odds of any inner and outer spin patterns are controlled
by the extreme log odds of the two separating surfaces. -/
theorem odds_le_cost (hr : r < R) (ha : A ⊆ inside D o r) (hh : H ⊆ outside D o R)
    (g : ↥D → ℝ) (hL : bandCost D o r R g ≤ L) :
    CrossRatioBound (blockWeight (coupling (graph D)) g A H)
      (1 + Real.exp L * bandCost D o r R g) :=
  (crossRatioBound_across_band hr ha hh (crossRatioBound_bandCost o hr g)).mono
    (blockWeight_nonneg _ _ _ _) (exp_cost_le (bandCost_nonneg o hr g) hL)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → ↥D) (w : ι → E) [MeasurableSpace E] [BorelSpace E]

theorem measurable_field : Measurable (Gibbs.field a w) := by
  refine Measurable.of_eval fun i => ?_
  unfold Gibbs.field
  refine Finset.measurable_sum _ fun j _ => ?_
  split
  · exact (innerSL ℝ (w j)).continuous.measurable
  · exact measurable_const

variable [FiniteDimensional ℝ E]

/-- Law of the observations when the signal is drawn from the ordinary
finite critical zero-field model. -/
def reportLaw : Measure E :=
  densityMeasure (stdGaussian E) (Mixture.density (Gibbs.gridPrior D)
    (Signal.linear w (Gibbs.spin a)))

/-- Law of the actual random field used for posterior spin predictions. -/
def fieldLaw : Measure (↥D → ℝ) := (reportLaw a w).map (Gibbs.field a w)

theorem reportLaw_probability : IsProbabilityMeasure (reportLaw a w) :=
  (Mixture.isDensity _ (Signal.linear w (Gibbs.spin a)) (Gibbs.gridPrior_nonneg D) (Gibbs.gridPrior_sum D)).isProbabilityMeasure

theorem fieldLaw_probability : IsProbabilityMeasure (fieldLaw a w) := by
  exact (Measure.isProbabilityMeasure_map_iff (measurable_field a w).aemeasurable).mpr
    (reportLaw_probability a w)

theorem integral_cost (o : Site) (r R : ℕ) :
    (∫ g, bandCost D o r R g ∂fieldLaw a w) =
      ∫ y, Mixture.density (Gibbs.gridPrior D) (Signal.linear w (Gibbs.spin a)) y *
        bandCost D o r R (Gibbs.field a w y) ∂stdGaussian E := by
  have hp := Mixture.isDensity _ (Signal.linear w (Gibbs.spin a))
    (Gibbs.gridPrior_nonneg D) (Gibbs.gridPrior_sum D)
  rw [fieldLaw, integral_map (measurable_field a w).aemeasurable
    (measurable_cost D o r R).aestronglyMeasurable, reportLaw, hp.integral_densityMeasure]
  rfl

theorem integrable_cost (hr : r < R) (hL : ∀ g : ↥D → ℝ, bandCost D o r R g ≤ L) :
    Integrable (fun y => Mixture.density (Gibbs.gridPrior D) (Signal.linear w (Gibbs.spin a)) y *
      bandCost D o r R (Gibbs.field a w y)) (stdGaussian E) := by
  have hp := Mixture.isDensity _ (Signal.linear w (Gibbs.spin a))
    (Gibbs.gridPrior_nonneg D) (Gibbs.gridPrior_sum D)
  have := hp.isProbabilityMeasure
  apply (hp.integrable_densityMeasure_iff _).mp
  refine Integrable.of_bound ((measurable_cost _ _ _ _).comp
    (measurable_field a w)).aestronglyMeasurable L (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (bandCost_nonneg o hr _)]
  exact hL _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An upper bound valid for each report value, with the entire exterior
pattern available as an arbitrary bounded test. -/
theorem posterior_cov_le (hw : Signal.Orthogonal w) (hr : r < R)
    (ha : A ⊆ inside D o r) (hh : H ⊆ outside D o R)
    (hu : SpinLocal A u) (hv : SpinLocal H v) (hu' : ∀ σ, |u σ| ≤ 1) (hv' : ∀ σ, |v σ| ≤ 1)
    (hL : ∀ g : ↥D → ℝ, bandCost D o r R g ≤ L) (y : E) :
    |Mixture.cov (Gibbs.gridPrior D) (Signal.linear w (Gibbs.spin a)) u v y| ≤
      Real.exp L * bandCost D o r R (Gibbs.field a w y) := by
  have he := odds_le_cost hr ha hh (Gibbs.field a w y) (hL _)
  rw [← zero_add (Gibbs.field a w y)] at he
  have hn : 1 ≤ 1 + Real.exp L * bandCost D o r R (0 + Gibbs.field a w y) :=
    le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (bandCost_nonneg o hr _))
  simpa only [Gibbs.gridPrior, zero_add, add_sub_cancel_left] using
    Transfer.posterior_cov_le hw hu hv hu' hv' y hn he

/-- The cost of replacing the inner test by its posterior prediction is
bounded by the expectation of the band cost in the true field law. -/
theorem pairing_le (hw : Signal.Orthogonal w) (hr : r < R)
    (ha : A ⊆ inside D o r) (hh : H ⊆ outside D o R)
    (hu : SpinLocal A u) (hv : SpinLocal H v) (hu' : ∀ σ, |u σ| ≤ 1) (hv' : ∀ σ, |v σ| ≤ 1)
    (hL : ∀ g : ↥D → ℝ, bandCost D o r R g ≤ L) :
    |∑ σ, Gibbs.gridPrior D σ * u σ * v σ| ≤
      Real.exp L * (∫ g, bandCost D o r R g ∂fieldLaw a w) +
        Transfer.prediction (Gibbs.gridPrior D) (Signal.linear w (Gibbs.spin a)) u := by
  have hcost := (integrable_cost a w hr hL).const_mul (Real.exp L)
  have hc : Integrable (fun y => Mixture.density (Gibbs.gridPrior D)
      (Signal.linear w (Gibbs.spin a)) y * (Real.exp L * bandCost D o r R (Gibbs.field a w y)))
      (stdGaussian E) := by
    simpa only [mul_left_comm (Real.exp L)] using hcost
  rw [integral_cost, ← integral_const_mul]
  have he := Transfer.pairing_le_of_cov (u := u) (Gibbs.gridPrior_nonneg D)
    (Gibbs.gridPrior_sum D) hv' (Eventually.of_forall (posterior_cov_le a w hw hr ha hh hu hv
      hu' hv' hL)) hc
  simpa only [mul_left_comm (Real.exp L)] using he

end UniqueCFT.Sharp

end
