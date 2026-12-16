module

public import UniqueCFT.Observation.MixtureFactor
public import UniqueCFT.Observation.Entropy.Tensor

/-! One local deformation of a finite Gaussian readout. The two endpoints
use the same prior and agree outside the changed region. The true input
can use a different finite spin space and a different signal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory

/-- A common orthogonal splitting, two model signals, and one actual input.
There is no assumption on any likelihood moments in this data. -/
structure LocalExperiment (E B F Ω Ω' : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype Ω] [Fintype Ω'] where
  L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)
  p : Ω → ℝ
  q : Ω' → ℝ
  hp : ∀ i, 0 ≤ p i
  hp1 : ∑ i, p i = 1
  hq : ∀ i, 0 ≤ q i
  hq1 : ∑ i, q i = 1
  S : Ω → E
  T : Ω → E
  U : Ω' → E
  same : exterior L S = exterior L T

namespace LocalExperiment

variable {E B F Ω Ω' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [Fintype Ω] [Fintype Ω'] (e : LocalExperiment E B F Ω Ω')

/-- Model prior updated only with the exterior data. -/
def prior : B → Ω → ℝ := posterior e.p (exterior e.L e.S)

/-- Conditional model densities, with optional amplitude for tail estimates. -/
def firstAt (t : ℝ) : B × F → ℝ :=
  conditionalDensity e.prior (fun i => t • interiorSignal e.L e.S i)

def lastAt (t : ℝ) : B × F → ℝ :=
  conditionalDensity e.prior (fun i => t • interiorSignal e.L e.T i)

def first : B × F → ℝ := conditionalDensity e.prior (interiorSignal e.L e.S)
def last : B × F → ℝ := conditionalDensity e.prior (interiorSignal e.L e.T)
def input : B × F → ℝ := interiorDensity e.L e.q e.U

/-- Common exterior likelihood of the two endpoint models. -/
def factor (y : E) : ℝ := density e.p (exterior e.L e.S) (Gaussian.split e.L y).1

theorem factor_pos (y : E) : 0 < e.factor y := density_pos _ _ e.hp e.hp1 _

theorem first_factor (y : E) : density e.p e.S y = e.factor y * e.first (Gaussian.split e.L y) :=
  density_factor e.L e.p e.S e.hp e.hp1 y

theorem last_factor (y : E) : density e.p e.T y = e.factor y * e.last (Gaussian.split e.L y) := by
  unfold factor last prior
  rw [e.same]
  exact density_factor e.L e.p e.T e.hp e.hp1 y

theorem prior_nonneg (b : B) (i : Ω) : 0 ≤ e.prior b i :=
  posterior_nonneg _ _ e.hp e.hp1 b i

theorem prior_sum (b : B) : ∑ i, e.prior b i = 1 := sum_posterior _ _ e.hp e.hp1 b

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]

/-- Distribution of the exterior under the true input. -/
def outsideLaw : Measure B := densityMeasure (stdGaussian B) (density e.q (exterior e.L e.U))

instance outsideLaw_probability : IsProbabilityMeasure e.outsideLaw :=
  (isDensity e.q _ e.hq e.hq1).isProbabilityMeasure

omit [FiniteDimensional ℝ B] in
theorem measurable_prior (i : Ω) : Measurable (fun b => e.prior b i) :=
  measurable_posterior _ _ i

variable {κ : Type*} [Fintype κ]

/-- Order-by-order squared tensor distance under the true exterior law. -/
def discrepancy (b : OrthonormalBasis κ ℝ F) : ℕ → ℝ :=
  conditionalMomentDistanceSq e.outsideLaw e.prior e.prior
    (interiorSignal e.L e.S) (interiorSignal e.L e.T) b

variable [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

/-- Reference for local estimates, with independent fresh interior noise. -/
def reference : Measure (B × F) := e.outsideLaw.prod (stdGaussian F)

instance reference_probability : IsProbabilityMeasure e.reference := by
  unfold reference
  infer_instance

theorem first_density : IsDensity e.reference e.first :=
  isDensity_interiorDensity e.L e.p e.S e.hp e.hp1 e.outsideLaw

theorem last_density : IsDensity e.reference e.last :=
  isDensity_conditionalDensity e.outsideLaw _ _ e.measurable_prior e.prior_nonneg e.prior_sum

theorem input_density : IsDensity e.reference e.input :=
  isDensity_interiorDensity e.L e.q e.U e.hq e.hq1 e.outsideLaw

theorem tensorEstimate (b : OrthonormalBasis κ ℝ F) {K t : ℝ} (ht : 1 < t)
    (h₁ : RpowBound e.reference (e.firstAt t) 2 K)
    (h₂ : RpowBound e.reference (e.lastAt t) 2 K) :
    TensorEstimate e.reference e.first e.last (e.discrepancy b) (2 * K) (t ^ 2)⁻¹ :=
  conditionalTensorEstimate e.outsideLaw e.prior e.prior _ _ b
    e.measurable_prior e.prior_nonneg e.prior_sum
    e.measurable_prior e.prior_nonneg e.prior_sum ht h₁ h₂

theorem localMoments {p K : ℝ}
    (h₁ : RpowBound e.reference e.first (-p) K)
    (h₂ : RpowBound e.reference e.last (-p) K)
    (h₃ : RpowBound e.reference e.input p K) :
    LocalMoments e.reference e.first e.last e.input p K :=
  ⟨e.first_density, e.last_density, e.input_density, h₁, h₂, h₃⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Actual distribution of the full readout. -/
def inputLaw : Measure E := densityMeasure (stdGaussian E) (density e.q e.U)

omit [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
instance inputLaw_probability : IsProbabilityMeasure e.inputLaw :=
  (isDensity _ _ e.hq e.hq1).isProbabilityMeasure

theorem split_input :
    MeasurePreserving (Gaussian.split e.L) e.inputLaw (densityMeasure e.reference e.input) :=
  measurePreserving_split e.L e.q e.U e.hq e.hq1

/-- Pull the conditional log estimate back to the full input measure. -/
theorem log_change {D : ℝ} (hD : 0 ≤ D)
    (h : LogMomentBound e.reference e.first e.last e.input D) :
    L2Bound e.inputLaw (fun y => Real.log (density e.p e.T y) - Real.log (density e.p e.S y)) D :=
  h.pullback_of_factor e.first_density e.last_density e.input_density hD e.split_input
    (Filter.Eventually.of_forall e.factor_pos) (Filter.Eventually.of_forall e.first_factor)
    (Filter.Eventually.of_forall e.last_factor)

end LocalExperiment
end UniqueCFT.Observation.Mixture
end
