module

public import UniqueCFT.Lattice.Report.AtField
public import UniqueCFT.Lattice.Report.QuantizeGap
import NonzeroQFT.Magnetization
import Mathlib.Tactic.Linarith

/-! One finite observation rule works for all meshes approaching a field.
The approximation is chosen at the field law and then transferred by
weak convergence. No uniform exponential moment of the signal is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Quadrature

open MeasureTheory Filter ProbabilityTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)
open scoped Classical Topology BoundedContinuousFunction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : TemperedField → E} (q : SimpleFunc E E) (hW : Continuous W)

include hW

theorem continuous_average : Continuous fun μ : FieldLaw => ∫ ω, cost q (W ω) ∂μ.toMeasure := by
  let f : TemperedField →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun ω => cost q (W ω), (continuous_cost q).comp hW⟩ 2 (by
      intro ω η
      change dist (cost q (W ω)) (cost q (W η)) ≤ 2
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [cost_nonneg q (W ω), cost_nonneg q (W η),
        cost_le q (W ω), cost_le q (W η)])
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

theorem average_tendsto (μ : FieldLaw) :
    Tendsto (fun n => ∫ ω, cost (rounded E n) (W ω) ∂μ.toMeasure) atTop (𝓝 0) := by
  rw [← show (∫ _ : TemperedField, (0 : ℝ) ∂μ.toMeasure) = 0 from by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
    (fun n => ((continuous_cost (rounded E n)).comp hW).measurable.aestronglyMeasurable)
    (integrable_const _) ?_ (ae_of_all _ fun ω => cost_tendsto (W ω))
  exact fun n => ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (cost_nonneg _ _)]
    exact cost_le _ _

theorem exists_grid (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    {ε : ℝ} (he : 0 < ε) :
    ∃ q : SimpleFunc E E, ∀ᶠ a in atField ν p μ,
      (∫ σ, cost q (W (normalizedMagnetization ν p a σ)) ∂ν.val.toMeasure) ≤ ε := by
  obtain ⟨n, hn⟩ := ((average_tendsto hW μ).eventually_lt_const he).exists
  have hh := (((continuous_average (rounded E n) hW).tendsto μ).comp
    (tendsto_law_atField (ν := ν) (p := p))).eventually_le_const hn
  refine ⟨rounded E n, ?_⟩
  filter_upwards [atField_pos, hh] with a ha he'
  have hc : Continuous (normalizedMagnetization ν p a) :=
    (continuous_const_smul _).comp (continuous_rawMagnetization ha)
  change (∫ ω, cost (rounded E n) (W ω) ∂(normalizedFieldLaw ν p a).toMeasure) ≤ ε at he'
  rw [normalizedFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (f := fun ω => cost (rounded E n) (W ω)) hc.measurable.aemeasurable
      (((continuous_cost (rounded E n)).comp hW).measurable.aestronglyMeasurable)] at he'
  exact he'

/-- A positive finite observation associated with a field signal. -/
def sensor : Sensor ↥(nodes (stdGaussian E) q) where
  read ω := rule q (W ω)
  continuous u := (continuous_rule q u).comp hW

omit [BorelSpace E] in
theorem sensor_supported (ν : CriticalState) (p : NormalizationTest)
    {a : ℝ} {s : Finset Site}
    (h : Transfer.Reads s (W ∘ normalizedMagnetization ν p a)) :
    (sensor q hW).Supported ν p a s :=
  fun σ τ he => congrArg (rule q) (h σ τ he)

end UniqueCFT.Report.Quadrature
end
