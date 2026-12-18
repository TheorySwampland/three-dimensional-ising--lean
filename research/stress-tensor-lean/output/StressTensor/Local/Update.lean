module

public import StressTensor.Local.Posterior

/-! The change of the noise-integrated score against an exterior test
is governed by the posterior update of that test. The estimate uses only
the energy of the velocity and the actual posterior discrepancy. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

theorem pair_l2 {X : Type*} [MeasurableSpace X] {ρ : Measure X} {u v : X → ℝ} {a b : ℝ}
    (hu : L2Bound ρ u a) (hv : L2Bound ρ v b) :
    |∫ x, u x * v x ∂ρ| ≤ a*b := by
  have hi : (∫ x, u x * v x ∂ρ) = ⟪hv.memLp.toLp v, hu.memLp.toLp u⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.memLp.coeFn_toLp, hv.memLp.coeFn_toLp] with x hux hvx
    rw [hux, hvx, Real.inner_apply, mul_comm]
  rw [hi, mul_comm a]
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul hv.norm_le hu.norm_le (norm_nonneg _) hv.nonneg)

variable {Ω E B F : Type*} [Fintype Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Posterior mean gained by reading the additional subspace. -/
def update (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (p : Ω → ℝ) (S : Ω → E) (g : Ω → ℝ) : E → ℝ :=
  mean p S g - mean p (exterior L S) g ∘ retained L

variable (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (p : Ω → ℝ) (S V : Ω → E) (g : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
include hp h1

theorem update_memLp : MemLp (update L p S g) 2 (reportLaw p S) :=
  (mean_memLp p S g hp h1).sub ((mean_memLp p (exterior L S) g hp h1).comp_measurePreserving
    (measurePreserving_exterior L p S hp h1))

theorem pairing_change :
    pairing p S V g - pairing p (exterior L S) (exterior L V) g =
      ∫ y, score p S V y * update L p S g y ∂reportLaw p S := by
  have := probability_report p S hp h1
  have hs := score_memLp p S V hp h1
  have hm := mean_memLp p (exterior L S) g hp h1
  have hu : MemLp (mean p (exterior L S) g ∘ retained L) 2 (reportLaw p S) :=
    hm.comp_measurePreserving (measurePreserving_exterior L p S hp h1)
  have he := covariance_project L p S V hp h1 _ (contDiff_mean p (exterior L S) g hp h1).continuous.measurable
    (fun i => mean_shift_memLp p (exterior L S) g hp h1 (exterior L S i))
  rw [← covariance_mean p S V g hp h1,
    ← covariance_mean p (exterior L S) (exterior L V) g hp h1, ← he,
    ← covariance_sub_right hs (mean_memLp p S g hp h1) hu,
    covariance_eq_sub hs ((mean_memLp p S g hp h1).sub hu),
    integral_score_zero _ _ _ hp h1, zero_mul, sub_zero]
  rfl

theorem pairing_change_le {a b : ℝ} (hs : L2Bound (reportLaw p S) (score p S V) a)
    (hu : L2Bound (reportLaw p S) (update L p S g) b) :
    |pairing p S V g - pairing p (exterior L S) (exterior L V) g| ≤ a * b := by
  rw [pairing_change L p S V g hp h1]
  exact pair_l2 hs hu

theorem pairing_change_energy {a b : ℝ} (ha : 0 ≤ a) (hv : ∀ i, ‖V i‖ ≤ a)
    (hu : L2Bound (reportLaw p S) (update L p S g) b) :
    |pairing p S V g - pairing p (exterior L S) (exterior L V) g| ≤ a * b :=
  pairing_change_le L p S V g hp h1 (score_l2_of_norm p S V hp h1 ha hv) hu

/-- A bound for every new report with envelope depending on the old
report alone is enough. No uniformity over the old report is required. -/
theorem update_l2_of_envelope {a : ℝ} {d : B → ℝ}
    (hd : L2Bound (reportLaw p (exterior L S)) d a)
    (he : ∀ y, |update L p S g y| ≤ d (retained L y)) :
    L2Bound (reportLaw p S) (update L p S g) a := by
  have h := hd.comp (show MeasurePreserving (retained L) (reportLaw p S)
      (reportLaw p (exterior L S)) from measurePreserving_exterior L p S hp h1)
  have hu := update_memLp L p S g hp h1
  apply L2Bound.of_integral_le hu h.nonneg
  refine (integral_mono hu.integrable_sq h.memLp.integrable_sq fun y => ?_).trans h.integral_le
  exact sq_le_sq.mpr ((he y).trans (le_abs_self _))

end StressTensor.Local
end
