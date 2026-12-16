module

public import UniqueCFT.Observation.MixturePosterior
import Mathlib.Tactic.FieldSimp

/-! Two replicas conditioned on the same Gaussian report. Multiplying their
conditional event probability by both likelihoods cancels both normalizers.
After integration the erased replicas acquire exactly the exponential overlap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory Gaussian
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

/-- A test of two independent configurations, for example the conditional
probability of an event involving further auxiliary randomness. -/
def pairMean (p : Ω → ℝ) (q : Ω' → ℝ) (w : Ω → Ω' → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * q j * w i j

/-- Conditional test under two independent replicas having seen the same report. -/
def replica (p : Ω → ℝ) (q : Ω' → ℝ) (S : Ω → E) (T : Ω' → E)
    (w : Ω → Ω' → ℝ) (y : E) : ℝ :=
  pairMean (posterior p S y) (posterior q T y) w

variable (p : Ω → ℝ) (q : Ω' → ℝ) (S : Ω → E) (T : Ω' → E) (w : Ω → Ω' → ℝ)

theorem pairMean_nonneg (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hw : ∀ i j, 0 ≤ w i j) : 0 ≤ pairMean p q w :=
  Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp i) (hq j)) (hw i j)

theorem pairMean_le_one (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hw : ∀ i j, w i j ≤ 1) : pairMean p q w ≤ 1 := by
  calc
    _ ≤ ∑ i, ∑ j, p i * q j := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (mul_nonneg (hp i) (hq j)) (hw i j)
    _ = _ := by rw [← Finset.sum_mul_sum, hp1, hq1, one_mul]

variable (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
include hp hp1 hq hq1

theorem replica_nonneg (hw : ∀ i j, 0 ≤ w i j) (y : E) :
    0 ≤ replica p q S T w y :=
  pairMean_nonneg _ _ w (posterior_nonneg p S hp hp1 y) (posterior_nonneg q T hq hq1 y) hw

theorem replica_le_one (hw : ∀ i j, w i j ≤ 1) (y : E) :
    replica p q S T w y ≤ 1 :=
  pairMean_le_one _ _ w (posterior_nonneg p S hp hp1 y) (sum_posterior p S hp hp1 y)
    (posterior_nonneg q T hq hq1 y) (sum_posterior q T hq hq1 y) hw

theorem continuous_replica : Continuous (replica p q S T w) := by
  have hpost (i : Ω) : Continuous fun y => posterior p S y i :=
    (continuous_const.mul (continuous_kernel (S i))).div (continuous_density p S)
      fun y => (density_pos p S hp hp1 y).ne'
  have hpost' (j : Ω') : Continuous fun y => posterior q T y j :=
    (continuous_const.mul (continuous_kernel (T j))).div (continuous_density q T)
      fun y => (density_pos q T hq hq1 y).ne'
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ((hpost i).mul (hpost' j)).mul continuous_const

theorem density_mul_replica (y : E) :
    density p S y * density q T y * replica p q S T w y = weightedPair p q S T w y := by
  have h₁ := (density_pos p S hp hp1 y).ne'
  have h₂ := (density_pos q T hq hq1 y).ne'
  unfold replica pairMean weightedPair
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold posterior
  field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_density_mul_replica :
    Integrable (fun y => density p S y * density q T y * replica p q S T w y)
      (stdGaussian E) := by
  simp only [density_mul_replica p q S T w hp hp1 hq hq1]
  exact integrable_weightedPair _ _ _ _ _

theorem integral_density_mul_replica :
    (∫ y, density p S y * density q T y * replica p q S T w y ∂stdGaussian E) =
      ∑ i, ∑ j, p i * q j * w i j * Real.exp ⟪S i, T j⟫ := by
  simp only [density_mul_replica p q S T w hp hp1 hq hq1, integral_weightedPair]

end UniqueCFT.Observation.Mixture
end
