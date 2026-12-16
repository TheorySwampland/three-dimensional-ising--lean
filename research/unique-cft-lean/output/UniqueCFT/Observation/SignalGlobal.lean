module

public import UniqueCFT.Observation.SignalColor
public import UniqueCFT.Observation.Signal
public import UniqueCFT.Observation.Entropy.Moment
import Mathlib.Tactic.Linarith

/-! Amplified density second moments on a fixed domain. The microscopic
mesh enters through a finite telescope of conditional spin predictors.
Geometrically decreasing deviation parameters give a mesh-independent
bound for every fixed amplitude. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

open MeasureTheory ProbabilityTheory Mixture

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

theorem subgaussian_telescope (p : Ω → ℝ) (H : ℕ → Ω → ℝ) (N : ℕ) (a : ℕ → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (hstep : ∀ k < N, Subgaussian p (fun ω => H k ω - H (k + 1) ω) (a k)) :
    Subgaussian p (fun ω => H 0 ω - H N ω) (∑ k ∈ Finset.range N, a k) := by
  have h := Subgaussian.sum (Finset.range N) (fun k ω => H k ω - H (k + 1) ω)
    a hp h1 (fun k hk => hstep k (Finset.mem_range.mp hk))
  simpa only [Finset.sum_range_sub' (fun k => H k _) N] using h

theorem geometric_cost_le (N : ℕ) (a : ℕ → ℝ) {A θ : ℝ}
    (hA : 0 ≤ A) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (ha : ∀ k < N, a k ≤ A * θ ^ (N - 1 - k)) :
    (∑ k ∈ Finset.range N, a k) ≤ A / (1 - θ) := by
  calc
    _ ≤ ∑ k ∈ Finset.range N, A * θ ^ (N - 1 - k) :=
      Finset.sum_le_sum fun k hk => ha k (Finset.mem_range.mp hk)
    _ = A * ∑ k ∈ Finset.range N, θ ^ k := by
      rw [← Finset.mul_sum, Finset.sum_range_reflect (fun k => θ ^ k)]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (sum_le_hasSum _ (fun k _ => pow_nonneg hθ k) (hasSum_geometric_of_lt_one hθ hθ')) hA

variable {p : Ω → ℝ} (w : I → ℝ) (σ : I → Ω → ℝ)

omit [Fintype Ω] in
/-- A deterministic bound for the last scale. -/
theorem pairOverlap_le {d r : ℝ} (hw : ∀ i, |w i| ≤ d) (hσ : ∀ i ω, |σ i ω| ≤ r)
    (z : Ω × Ω) : pairOverlap w σ z ≤ (Fintype.card I : ℝ) * (d * r ^ 2) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [pairValue, abs_mul, abs_mul, sq]
  exact mul_le_mul (hw i)
    (mul_le_mul (hσ i _) (hσ i _) (abs_nonneg _) ((abs_nonneg _).trans (hσ i z.1)))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (hw i))

/-- Exponential overlap moment obtained by peeling the terminal scale
off the centered telescope. -/
theorem exp_pairOverlap_le (H : ℕ → I → Ω → ℝ) (N : ℕ) (a : ℕ → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (hzero : H 0 = σ)
    (hstep : ∀ k < N, Subgaussian (pairWeight p)
      (fun z => pairOverlap w (H k) z - pairOverlap w (H (k + 1)) z) (a k))
    {D B : ℝ} (ha : (∑ k ∈ Finset.range N, a k) ≤ D)
    (hterminal : ∀ z, pairOverlap w (H N) z ≤ B) (t : ℝ) :
    (∑ z, pairWeight p z * Real.exp (t ^ 2 * pairOverlap w σ z)) ≤
      Real.exp (D ^ 2 * (t ^ 2) ^ 2 / 2 + t ^ 2 * B) := by
  have h := (subgaussian_telescope (pairWeight p) (fun k => pairOverlap w (H k))
    N a (pairWeight_nonneg hp) (pairWeight_sum h1) hstep).mono ha
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.bound (t ^ 2)) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [mul_assoc, ← Real.exp_add, hzero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pairWeight_nonneg hp z)
  rw [mul_sub]
  linarith only [mul_le_mul_of_nonneg_left (hterminal z) (sq_nonneg t)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {v : I → E}

theorem Orthogonal.integral_amplified_density_sq (hv : Orthogonal v) (p : Ω → ℝ) (t : ℝ) :
    (∫ y, density p (fun i => t • linear v σ i) y ^ 2 ∂stdGaussian E) =
      ∑ z, pairWeight p z * Real.exp (t ^ 2 * pairOverlap (fun i => ‖v i‖ ^ 2) σ z) := by
  simp only [sq, integral_density_mul_smul, Fintype.sum_prod_type, pairWeight,
    pairOverlap, pairValue, hv.inner_linear_linear, mul_assoc]

/-- Amplification does not have to remain below a fixed small-box
threshold: the bound holds for every real t. -/
theorem Orthogonal.rpowBound_of_telescope (hv : Orthogonal v)
    (H : ℕ → I → Ω → ℝ) (N : ℕ) (a : ℕ → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (hzero : H 0 = σ)
    (hstep : ∀ k < N, Subgaussian (pairWeight p)
      (fun z => pairOverlap (fun i => ‖v i‖ ^ 2) (H k) z -
        pairOverlap (fun i => ‖v i‖ ^ 2) (H (k + 1)) z) (a k))
    {A θ B : ℝ} (hA : 0 ≤ A) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (ha : ∀ k < N, a k ≤ A * θ ^ (N - 1 - k))
    (hterminal : ∀ z, pairOverlap (fun i => ‖v i‖ ^ 2) (H N) z ≤ B) (t : ℝ) :
    RpowBound (stdGaussian E) (density p (fun i => t • linear v σ i)) 2
      (Real.exp ((A / (1 - θ)) ^ 2 * (t ^ 2) ^ 2 / 2 + t ^ 2 * B)) := by
  constructor
  · simp only [Real.rpow_two]
    exact integrable_density_sq _ _
  · simp only [Real.rpow_two]
    rw [hv.integral_amplified_density_sq]
    exact exp_pairOverlap_le _ σ H N a hp h1 hzero hstep
      (geometric_cost_le N a hA hθ hθ' ha) hterminal t

end UniqueCFT.Observation.Signal
end
