module

public import UniqueCFT.Model.Contact
import Mathlib.Tactic.Linarith

/-!
# Equality of the two readings on a balanced magnetic tangent

The contact envelope is an extended real until its integrability has
been established. Once the continuum arm argument gives the reverse
inequality almost everywhere, every intermediate comparison is sharp
at almost every logarithmic radius.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Selection Selection.Loop Entropy.Sweep Filter Set Real MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ}
    {t : ℕ → ℝ} {μ : FieldLaw} {y x : ℝ} {i : FieldLaw → ℝ → ℝ}

/-- Strip value in physical units at logarithmic radius s. -/
def stripDensity (i : FieldLaw → ℝ → ℝ) (μ : FieldLaw) (s : ℝ) : ℝ :=
  exp s * i μ (2*exp s)

theorem HasStripReading.density_nonneg (hi : HasStripReading ν p i)
    (hm : μ ∈ magneticLimitSet ν p) (s : ℝ) : 0 ≤ stripDensity i μ s := by
  obtain ⟨_, _, h⟩ := hi.uniform
  exact mul_nonneg (exp_pos _).le (h μ hm _ (mul_pos two_pos (exp_pos s))).1

theorem HasStripReading.density_integrable (hi : HasStripReading ν p i)
    (hm : μ ∈ magneticLimitSet ν p) (hα : 0 < α) :
    Integrable (fun s => timeKernel α s * stripDensity i μ s) := by
  obtain ⟨B, _, hb⟩ := hi.uniform
  have hm' : Continuous (fun s : ℝ => i μ (2*exp s)) :=
    (hi.convex hm).continuousOn isOpen_Ioi |>.comp_continuous (continuous_exp.const_mul 2)
      (fun s => mul_pos two_pos (exp_pos s))
  have hv : Measurable (stripDensity i μ) := continuous_exp.measurable.mul hm'.measurable
  apply ((kernel_integrable hα).mul_const (B/2)).mono'
    ((measurable_kernel α).mul hv).aestronglyMeasurable
  filter_upwards with s
  change ‖timeKernel α s * stripDensity i μ s‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (timeKernel_nonneg hα _) (hi.density_nonneg hm s))]
  apply mul_le_mul_of_nonneg_left _ (timeKernel_nonneg hα s)
  unfold stripDensity
  linarith only [(hb μ hm _ (mul_pos two_pos (exp_pos s))).2]

theorem BalancedTangent.strip_integral (h : BalancedTangent ν p α t μ y x)
    (hi : HasStripReading ν p i) (hα : 0 < α) :
    (∫⁻ s, ENNReal.ofReal (timeKernel α s) * ENNReal.ofReal (stripDensity i μ s)) =
      ENNReal.ofReal x := by
  have hm : μ ∈ magneticLimitSet ν p := ⟨_, h.field⟩
  have hp : 0 ≤ᵐ[volume] (fun s => timeKernel α s * stripDensity i μ s) :=
    Eventually.of_forall fun s => mul_nonneg (timeKernel_nonneg hα s) (hi.density_nonneg hm s)
  have he := ofReal_integral_eq_lintegral_ofReal (hi.density_integrable hm hα) hp
  rw [h.identify_strip hi hα]
  simp_rw [ENNReal.ofReal_mul (timeKernel_nonneg hα _)] at he
  exact he.symm

/-- The saturation argument needs only a weighted integral identity on
one sequence. It does not need a continuous choice on other tangents. -/
theorem BalancedTangent.saturates_of_integral (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) {r : ℝ → ℝ} (hr : ∀ s, 0 ≤ r s)
    (hi : (∫⁻ s, ENNReal.ofReal (timeKernel α s) * ENNReal.ofReal (r s)) = ENNReal.ofReal x)
    (hg : ∀ᵐ s, r s ≤ (contactEnvelope ν t s).toReal) :
    y = x ∧ ∀ᵐ s, (contactEnvelope ν t s).toReal = r s := by
  let f := fun s => ENNReal.ofReal (timeKernel α s) * ENNReal.ofReal (r s)
  let g := fun s => ENNReal.ofReal (timeKernel α s) * contactEnvelope ν t s
  have hfg : f ≤ᵐ[volume] g := by
    filter_upwards [hg, h.envelope_finite hα] with s hs hf
    exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal hs).trans_eq
      (ENNReal.ofReal_toReal hf)) _
  have hf : (∫⁻ s, f s) = ENNReal.ofReal x := hi
  have hxy : ENNReal.ofReal x ≤ ENNReal.ofReal y :=
    hf.ge.trans ((lintegral_mono_ae hfg).trans (h.fatou hα))
  have heq := le_antisymm h.order ((ENNReal.ofReal_le_ofReal_iff h.nonnegative).mp hxy)
  refine ⟨heq, ?_⟩
  have he : f =ᵐ[volume] g :=
    ae_eq_of_ae_le_of_lintegral_le hfg (hf.trans_ne ENNReal.ofReal_ne_top)
      (((measurable_kernel α).ennreal_ofReal.mul (contactEnvelope_measurable ν t)).aemeasurable)
      ((h.fatou hα).trans_eq ((congrArg ENNReal.ofReal heq).trans hf.symm))
  filter_upwards [he] with s hs
  have hk := kernel_positive hα s
  have hp := hr s
  have ht := congrArg ENNReal.toReal hs.symm
  simp only [f, g, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le,
    ENNReal.toReal_ofReal hp] at ht
  exact mul_left_cancel₀ hk.ne' ht

/-- On this sequence, a lower comparison for the arm cost yields
simultaneous equality at almost every radius. -/
theorem BalancedTangent.saturates_ae (h : BalancedTangent ν p α t μ y x)
    (hi : HasStripReading ν p i) (hα : 0 < α)
    (hg : ∀ᵐ s, stripDensity i μ s ≤ (contactEnvelope ν t s).toReal) :
    y = x ∧ ∀ᵐ s, (contactEnvelope ν t s).toReal = stripDensity i μ s := by
  exact h.saturates_of_integral hα (hi.density_nonneg ⟨_, h.field⟩) (h.strip_integral hi hα) hg

end UniqueCFT
end
