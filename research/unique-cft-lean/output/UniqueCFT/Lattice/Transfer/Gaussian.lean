module

public import UniqueCFT.Entropy.Transfer.Report
public import UniqueCFT.Observation.MixturePosterior
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! A coupled limit of signals gives convergence of the normalized noisy
likelihoods. Only almost sure signal convergence is used. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory ProbabilityTheory Filter Entropy.Transfer Observation.Gaussian
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem kernel_le (x y : E) : kernel x y ≤ Real.exp (‖y‖ ^ 2 / 2) := by
  rw [kernel, Real.exp_le_exp]
  nlinarith [real_inner_le_norm x y, sq_nonneg (‖x‖ - ‖y‖)]

theorem continuous_shift_kernel (y : E) : Continuous fun x => kernel x y := by
  unfold kernel
  fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def noisyDensity (μ : Measure Ω) (S : Ω → E) (y : E) : ℝ :=
  ∫ ω, kernel (S ω) y ∂μ

theorem kernel_prod_integrable {S : Ω → E} (hs : Measurable S) :
    Integrable (fun z : Ω × E => kernel (S z.1) z.2) (μ.prod (stdGaussian E)) := by
  have hm : Measurable (fun z : Ω × E => kernel (S z.1) z.2) := by
    unfold kernel
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun ω => integrable_kernel (S ω), ?_⟩
  simp only [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _), integral_kernel]
  exact integrable_const _

theorem integral_noisyDensity {S : Ω → E} (hs : Measurable S) :
    (∫ y, noisyDensity μ S y ∂stdGaussian E) = 1 := by
  unfold noisyDensity
  rw [← integral_integral_swap (f := fun ω y => kernel (S ω) y) (kernel_prod_integrable hs)]
  simp [integral_kernel]

theorem likelihood_of_signals {S : ℕ → Ω → E} {X : Ω → E}
    (hs : ∀ n, Measurable (S n)) (hx : Measurable X)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => S n ω) atTop (𝓝 (X ω))) :
    LikelihoodLimit (stdGaussian E) (fun n => noisyDensity μ (S n)) (noisyDensity μ X) := by
  refine ⟨fun n y => integral_nonneg fun ω => (kernel_pos _ _).le,
    fun n => (kernel_prod_integrable (hs n)).integral_prod_right,
    fun n => integral_noisyDensity (hs n), ?_,
    (kernel_prod_integrable hx).integral_prod_right, integral_noisyDensity hx⟩
  refine ae_of_all _ fun y => ?_
  apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp (‖y‖ ^ 2 / 2))
  · exact fun n => ((continuous_shift_kernel y).measurable.comp (hs n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _)]
      exact kernel_le _ _
  · exact ht.mono fun ω hω => ((continuous_shift_kernel y).tendsto (X ω)).comp hω

end UniqueCFT.Transfer
end
