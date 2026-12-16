module

public import UniqueCFT.Observation.SignalVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A complete finite-scale criterion for a uniform amplified density
bound. The required inputs are local first-moment identities, scale
comparison, a coloring and elementary block cardinalities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

open ProbabilityTheory Mixture
open scoped Finset

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

/-- Local data for comparing two consecutive predictor scales. Here
`V` is a volume upper bound, `x` the relative block width, and `r` a
common pointwise envelope for both single-replica predictors. -/
structure PredictorStep (p : Ω → ℝ) (σ H K : I → Ω → ℝ)
    (C B A : Type*) (V L x r : ℝ) where
  coloring : Coloring I C B
  record : C → B → Ω → A
  before : ∀ c b, ∀ i ∈ coloring.sites c b, Predicts p (σ i) (H i) (record c b)
  after : ∀ c b, ∀ i ∈ coloring.sites c b, Predicts p (σ i) (K i) (record c b)
  separated : ∀ c b b', b' ≠ b → ∀ ω τ, record c b ω = record c b τ →
    ∀ i ∈ coloring.sites c b', H i ω = H i τ ∧ K i ω = K i τ
  size : ∀ c b, (#(coloring.sites c b) : ℝ) ≤ V * L ^ 2 * x ^ 3
  bound_before : ∀ i ω, |H i ω| ≤ r
  bound_after : ∀ i ω, |K i ω| ≤ r

variable {p : Ω → ℝ} {σ H K : I → Ω → ℝ} {C B A : Type*} [Fintype C] [Fintype B]

theorem PredictorStep.subgaussian {V L x r d M γ : ℝ}
    (step : PredictorStep p σ H K C B A V L x r)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (w : I → ℝ) (hw : ∀ i, |w i| ≤ d)
    (hV : (Fintype.card I : ℝ) ≤ V) (hL : 0 ≤ L) (hx : 0 < x) (hd : 0 ≤ d)
    (hM : 0 ≤ M) (hsize : V * d * r ^ 2 ≤ M * x ^ (-(2 * γ))) :
    Subgaussian (pairWeight p) (fun z => pairOverlap w H z - pairOverlap w K z)
      ((Fintype.card C : ℝ) * (2 * L * M * x ^ (3 / 2 - 2 * γ))) :=
  step.coloring.subgaussian p σ H K w step.record hp h1 step.before step.after step.separated
    hw step.bound_before step.bound_after (by positivity)
    (fun c => step.coloring.cost_le_scale c hV hL hx hd (step.size c) hsize)

/-- Relative block width, with k increasing from the finest to the coarsest block. -/
def dyadicWidth (N k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (N - 1 - k)

theorem dyadicWidth_pos (N k : ℕ) : 0 < dyadicWidth N k := by
  unfold dyadicWidth
  positivity

theorem dyadicWidth_rpow (N k : ℕ) (β : ℝ) :
    dyadicWidth N k ^ β = ((1 / 2 : ℝ) ^ β) ^ (N - 1 - k) := by
  unfold dyadicWidth
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]

/-- Uniform bound for a full telescope, including the initial raw spin
layer and a terminal scale. Block and record types may vary by level. -/
theorem Orthogonal.rpowBound_of_dyadic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {v : I → E} (hv : Orthogonal v)
    {J R : ℕ → Type*} [∀ k, Fintype (J k)]
    (P : ℕ → I → Ω → ℝ) (N : ℕ) (r : ℕ → ℝ)
    {V L d M γ : ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (hzero : P 0 = σ)
    (steps : ∀ k < N, PredictorStep p σ (P k) (P (k + 1)) C (J k) (R k)
      V L (dyadicWidth N k) (r k))
    (hw : ∀ i, ‖v i‖ ^ 2 ≤ d) (hV : (Fintype.card I : ℝ) ≤ V) (hL : 0 ≤ L)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hγ : γ < 3 / 4)
    (hsize : ∀ k < N, V * d * (r k) ^ 2 ≤ M * dyadicWidth N k ^ (-(2 * γ)))
    {r₀ : ℝ} (hterminal : ∀ i ω, |P N i ω| ≤ r₀) (hfinal : V * d * r₀ ^ 2 ≤ M)
    (t : ℝ) :
    RpowBound (stdGaussian E) (density p (fun i => t • linear v σ i)) 2
      (Real.exp ((((Fintype.card C : ℝ) * (2 * L * M)) /
        (1 - (1 / 2 : ℝ) ^ (3 / 2 - 2 * γ))) ^ 2 * (t ^ 2) ^ 2 / 2 + t ^ 2 * M)) := by
  have hw' (i : I) : |‖v i‖ ^ 2| ≤ d := by rw [abs_of_nonneg (sq_nonneg _)]; exact hw i
  let β := 3 / 2 - 2 * γ
  have hβ : 0 < β := by unfold β; linarith
  let a := fun k => (Fintype.card C : ℝ) * (2 * L * M * dyadicWidth N k ^ β)
  refine hv.rpowBound_of_telescope σ P N a hp h1 hzero
    (fun k hk => (steps k hk).subgaussian hp h1 _ hw' hV hL (dyadicWidth_pos N k)
      hd hM (hsize k hk)) (by positivity) (by positivity)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hβ) ?_ ?_ t
  · intro k _
    unfold a β
    rw [dyadicWidth_rpow, mul_assoc (Fintype.card C : ℝ)]
  · intro z
    refine (pairOverlap_le _ _ hw' hterminal z).trans ?_
    rw [mul_assoc] at hfinal
    exact (mul_le_mul_of_nonneg_right hV (mul_nonneg hd (sq_nonneg _))).trans hfinal

end UniqueCFT.Observation.Signal
end
