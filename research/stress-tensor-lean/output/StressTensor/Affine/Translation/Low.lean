module

public import StressTensor.Affine.Translation.Endpoint

/-! Low-mode score at a fixed strength. The Gaussian input law can be
mismatched, and the bound is uniform over signed tests of modulus ≤ 1. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Gaussian UniqueCFT.Observation.Mixture

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : Ω → ℝ} {s K H B : ℝ}

theorem score_endpoint (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hs : 1 ≤ s) (hk : 1 ≤ K) (hh : 1 ≤ H) {S T U : Ω → E}
    (hn : IntegralBound (stdGaussian E) (fun w => Real.exp (‖w‖^2 / K)) (Real.sqrt 2))
    (hd : (∑ i, p i * Real.exp (s^2 * ‖T i - S i‖^2 / K)) ≤ Real.sqrt 2)
    (hu : RpowBound (stdGaussian E) (density p U) 4 B)
    (hi : RpowBound (stdGaussian E) (density p S) (-4) B)
    (he : density p T = density p S) :
    IntegralBound (Local.reportLaw p U) (fun y => |Local.score p S (T-S) y|)
      (endpointCost s K H B + endpointCost s K H B) := by
  have h₁ := endpoint_integral hp h1 hs hk hh hn hd hu hi
  have h₂ := endpoint_integral hp h1 hs hk hh (S := T) (T := S) hn
    (by simpa only [norm_sub_rev (S _) (T _)] using hd) hu (by rwa [he])
  refine (h₁.add h₂).mono (Local.continuous_score _ _ _ hp h1).measurable.abs
    (fun _ => abs_nonneg _) (fun y => ?_)
  refine (shifted_score_le p hp h1 S T y (congrFun he y)).trans_eq ?_
  rw [endpoint, endpoint, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [add_mul, remainder_swap (T i) (S i)]

/-- The cost decays as an inverse power of the scale once K and H grow
sufficiently slowly compared with s and H dominates log B. -/
def lowCost (s K H B : ℝ) :=
  s / 2 * ((endpointCost s K H B + endpointCost s K H B) +
    (endpointCost s K H B + endpointCost s K H B))

theorem low_bound (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hs : 1 ≤ s) (hk : 1 ≤ K) (hh : 1 ≤ H) {S T R U : Ω → E}
    (hn : IntegralBound (stdGaussian E) (fun w => Real.exp (‖w‖^2 / K)) (Real.sqrt 2))
    (ht : (∑ i, p i * Real.exp (s^2 * ‖T i - S i‖^2 / K)) ≤ Real.sqrt 2)
    (hr : (∑ i, p i * Real.exp (s^2 * ‖R i - S i‖^2 / K)) ≤ Real.sqrt 2)
    (hu : RpowBound (stdGaussian E) (density p U) 4 B)
    (hi : RpowBound (stdGaussian E) (density p S) (-4) B)
    (he : density p T = density p S) (he' : density p R = density p S) :
    IntegralBound (Local.reportLaw p U)
      (fun y => |Local.score p S ((s / 2) • (T - R)) y|) (lowCost s K H B) := by
  have h₁ := score_endpoint hp h1 hs hk hh hn ht hu hi he
  have h₂ := score_endpoint hp h1 hs hk hh hn hr hu hi he'
  have hp' : 0 ≤ s / 2 := by positivity
  refine ((h₁.add h₂).scale hp').mono (Local.continuous_score _ _ _ hp h1).measurable.abs
    (fun _ => abs_nonneg _) (fun y => ?_)
  rw [Local.score_smul, abs_mul, abs_of_nonneg hp',
    show T - R = (T - S) - (R - S) by abel, Local.score_sub]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) hp'

end StressTensor.Affine.Translation
end
