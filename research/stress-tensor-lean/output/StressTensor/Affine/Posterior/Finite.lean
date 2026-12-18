module

public import StressTensor.Affine.Posterior.Array
import Mathlib.Tactic.Linarith

/-! Finite-volume estimates for the actual and model arrays. The global
and local thresholds in the proof are different. In particular no global
bound on the volume of the model or input domain is imposed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter MeasureTheory Real ProbabilityTheory UniqueCFT.Overlap
open UniqueCFT.Observation UniqueCFT.Observation.Gibbs UniqueCFT.Observation.Mixture
open UniqueCFT.Observation.Gaussian Local.Screen

def boxConditional (D : Finset Site) (b w : Site → ℝ) (n : ℕ) : Space D × Space D → ℝ :=
  conditionalDensity (exteriorPrior (sensor D b n)) (inputSignal (sensor D w n))

theorem finite_moments (ν : CriticalState) {d L p : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hp : 1 ≤ p) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ᶠ s : ℕ in atTop, ∀ k : ℝ, 1 ≤ k → k ≤ s →
      ∀ (D : Finset Site) (a b w : Site → ℝ) (x : Site),
      (∀ i, a i ^ 2 ≤ d / varianceScale ν s) →
      (∀ i, b i ^ 2 ≤ d / varianceScale ν s) →
      (∀ i, w i ^ 2 ≤ c / varianceScale ν k) →
      (∀ i, w i ≠ 0 → (latticeRadius (i - x) : ℝ) ≤ L * k) →
      ∀ n : ℕ, let ρ := (inputLaw (sensor D a n)).prod (stdGaussian (Space D))
      RpowBound ρ (boxConditional D b w n) p K ∧
        RpowBound ρ (boxConditional D b w n) (-p) K := by
  let ε := min (min 1 (gradientThreshold 2)) (gradientThreshold p / 4)
  have hε : 0 < ε := lt_min (lt_min one_pos (gradientThreshold_pos (by norm_num)))
    (div_pos (gradientThreshold_pos hp) (by norm_num))
  have hsmall : 4 * ε ≤ gradientThreshold p := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp (min_le_right _ _)
  have hε' : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ε ≤ gradientThreshold 2 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨A, hA, hArm⟩ := exists_arm_error ν
  obtain ⟨c, hc, h⟩ := choose_dose ν hd hL hε
  let K := exp (π ^ 2 / 4 * p ^ 2 * A) * √2
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr (by positivity)) (Real.one_le_sqrt.mpr (by norm_num))
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [h] with s hs
  intro k hk hks D a b w x ha hb hw hx n
  obtain ⟨r, M, t, u, hr, hdiam, ht, hu, hv, hw', hw''⟩ := hs k hk hks
  have htest := hu.window hr (Subtype.val : ↥(active w n) → ↥(box n))
    Subtype.val_injective (fun i j => (diameter w n hx i j).trans hdiam)
    (testArray D w n) (fun i => (sensor_le D w n hw i.val).trans hw'')
  have hinput (i : ↥(box n)) : ‖sensor D a n i‖ ^ 2 ≤ t / varianceScale ν r :=
    ((sensor_le D a n ha i).trans hv).trans
      ((le_add_of_nonneg_right ((sq_nonneg (a i.val)).trans ((ha i.val).trans hv))).trans_eq
        (by rw [← add_div, add_halves]))
  change RpowBound _ (boxConditional D b w n) p K ∧ RpowBound _ _ (-p) K
  unfold boxConditional
  rw [← test_signal]
  refine moments_of_nearby_input htest (separate D b n).orthogonal
    (restrict_orthogonal (separate D w n).orthogonal _) hp hε' hsmall hA.le hArm hr
    (gridPrior_nonneg (box n)) (gridPrior_sum (box n)) (inputSignal (sensor D a n))
    (fun i => localInput (sensor D b n) (sensor D a n) i.val r)
    (fun i => (range D a b n r).local_moment (separate D a n).orthogonal hr hr
      ht hε' h2 hinput i.val)
    (fun i => localBox i.val r) (fun i => localInclusion i.val r)
    (fun i => localCenter i.val r) (fun i => localBox_embedding i.val r)
    (fun _ => rfl) ?_ (fun i j _ => inner_localInput _ _ i.val r j)
  intro i
  apply ht.localBox le_rfl hr
  intro j
  rw [joinedDirection_sq, extended]
  exact (add_le_add ((sensor_le D b n hb _).trans hv)
    ((sensor_le D w n hw _).trans hw')).trans_eq (by rw [← add_div, add_halves])

end StressTensor.Affine.Posterior
end
