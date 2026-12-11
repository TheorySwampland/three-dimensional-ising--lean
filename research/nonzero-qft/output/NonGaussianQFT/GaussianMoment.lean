module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Moments.MGFAnalytic

/-! A single centered fourth moment can rule out all Gaussian marginal laws. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory ProbabilityTheory

/-- The moment recursion of a centered Gaussian, including the point mass at zero.
Differentiate the identity `M' t = v * t * M t` for its moment-generating function. -/
theorem gaussianReal_zero_moment_add_two (v : NNReal) (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 2) ∂gaussianReal 0 v) =
      (v : ℝ) * ((n + 1 : ℝ) * ∫ x : ℝ, x ^ n ∂gaussianReal 0 v) := by
  let M := mgf id (gaussianReal 0 v)
  have h₀ : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by simp
  have hmom (k : ℕ) : iteratedDeriv k M 0 = ∫ x : ℝ, x ^ k ∂gaussianReal 0 v :=
    iteratedDeriv_mgf_zero h₀ k
  have hder : deriv M = fun t => (v : ℝ) * (t * M t) := by
    simp only [M, mgf_id_gaussianReal, zero_mul, zero_add]
    funext t
    rw [((((hasDerivAt_id' t).fun_pow 2).const_mul (v : ℝ)).div_const 2).exp.deriv]
    norm_num
    ring
  rw [← hmom, ← hmom, iteratedDeriv_succ', hder, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul (f := fun t : ℝ => t) (g := M)
      (by fun_prop) (analyticAt_mgf h₀).contDiffAt,
    Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]

/-- A real Gaussian random variable of mean zero obeys the fourth-moment identity. -/
theorem fourth_moment_eq_of_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : NNReal}
    (h : HasLaw X (gaussianReal m v) μ) (hc : (∫ ω, X ω ∂μ) = 0) :
    (∫ ω, X ω ^ 4 ∂μ) = 3 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 := by
  rw [h.integral_eq, integral_id_gaussianReal] at hc
  subst m
  have hp (k : ℕ) : (∫ ω, X ω ^ k ∂μ) = ∫ x : ℝ, x ^ k ∂gaussianReal 0 v :=
    h.integral_comp (f := fun x => x ^ k) (by fun_prop)
  have h₂ : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = v := by
    simpa using gaussianReal_zero_moment_add_two v 0
  rw [hp, hp, gaussianReal_zero_moment_add_two v 2, h₂]
  norm_num
  ring

/-- A single centered test violating the fourth-moment identity witnesses the
comparator's non-Gaussian marginal condition. -/
theorem hasNonGaussianMarginal_of_fourth_ne {μ : FieldLaw} {f : RealTest}
    (hc : (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0)
    (h4 : (∫ ω : TemperedField, (ω f) ^ 4 ∂μ.toMeasure) ≠
      3 * (∫ ω : TemperedField, (ω f) ^ 2 ∂μ.toMeasure) ^ 2) :
    HasNonGaussianMarginal μ := by
  refine ⟨f, fun m v h => h4 ?_⟩
  have hX : HasLaw (fun ω : TemperedField => ω f) (gaussianReal m v) μ.toMeasure :=
    ⟨(continuous_eval_const f).aemeasurable, h⟩
  exact fourth_moment_eq_of_gaussianLaw hX hc

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
