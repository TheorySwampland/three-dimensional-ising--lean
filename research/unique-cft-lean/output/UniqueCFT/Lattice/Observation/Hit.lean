module

public import UniqueCFT.Lattice.Observation.Pinned
public import UniqueCFT.Observation.SignalRatio
import Mathlib.Tactic.Ring

/-!
The pinned response at a site is twice its hit probability. This form of
the identity has no division by the marginal terminal probabilities.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation RandomCurrent MeasureTheory ProbabilityTheory Filter
open IsingI.Harnack (coupling)
open scoped RealInnerProductSpace

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : Graph V L) (h : V → ℝ) (x : V)

theorem opposite_delta_hit (i : V) :
    opposite (coupling G) h x (delta i) = opposite (coupling G) h x (hit G x {i}) := by
  let J := coupling G
  have hs (σ τ : V → Bool) :
      delta x σ τ * delta i σ τ = delta x τ σ * delta i τ σ := by unfold delta; ring
  have he := independent_dissent J h x _ hs
  have htest : (fun σ τ => if σ x ≠ τ x then delta x σ τ * delta i σ τ else 0) =
      (fun σ τ => delta x σ τ * delta i σ τ) := by
    funext σ τ
    by_cases he : σ x = τ x
    · simp [he, delta]
    · exact ite_eq_left he
  have hm : opposite J h x (fun σ τ => delta x σ τ * delta i σ τ) =
      opposite J h x (delta i) := by
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    by_cases hp : σ x = true
    · by_cases hn : τ x = false
      · have hx : delta x σ τ = 1 := by norm_num [delta, hp, hn, DSS.sgn]
        simp only [hx, one_mul]
      · simp [pinnedLaw, pinMass, hn]
    · simp [pinnedLaw, pinMass, hp]
  rw [htest, independent_delta, hm] at he
  have ht := hit_covariance G h x i
  apply mul_left_cancel₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4)
    (pinProb_pos J h x true)) (pinProb_pos J h x false)).ne'
  dsimp [J] at *
  linarith only [he, ht]

/-- Adding any common orthogonal readout identifies the posterior mean gap
with twice the probability that the terminal disagreement cluster hits a site. -/
theorem meanGap_eq_hit {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r : ι → V) {w : ι → E}
    (hw : Signal.Orthogonal w) (i : ι) (y : E) :
    Signal.meanGap (pinnedLaw (coupling G) h x true) (pinnedLaw (coupling G) h x false)
      w (Gibbs.spin r) (Gibbs.spin r) i y =
      2 * opposite (coupling G) (h + Gibbs.field r w y) x (hit G x {r i}) := by
  rw [Signal.meanGap, Mixture.mean, Mixture.mean,
    pinnedLaw_posterior _ _ _ _ _ hw, pinnedLaw_posterior _ _ _ _ _ hw,
    ← opposite_delta_hit]
  let g := h + Gibbs.field r w y
  let p := pinnedLaw (coupling G) g x true
  let q := pinnedLaw (coupling G) g x false
  have hp : ∑ σ, p σ = 1 := pinnedLaw_sum _ _ _ _
  have hq : ∑ τ, q τ = 1 := pinnedLaw_sum _ _ _ _
  have he (σ τ : V → Bool) : 2 * (p σ * q τ * delta (r i) σ τ) =
      p σ * Gibbs.spin r i σ * q τ - p σ * (q τ * Gibbs.spin r i τ) := by
    unfold delta Gibbs.spin
    ring
  change (∑ σ, p σ * Gibbs.spin r i σ) - (∑ τ, q τ * Gibbs.spin r i τ) =
    2 * Mixture.pairMean p q (delta (r i))
  simp only [Mixture.pairMean, Finset.mul_sum _ _ (2 : ℝ), he, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hq, mul_one, ← Finset.sum_mul, hp, one_mul]

end UniqueCFT.Erasure
end
