module

public import StressTensor.Lower.Units
public import StressTensor.Joint.Spin.Test
import UniqueCFT.Limit.Equivalence

/-! Exact field unit of a variance-normalized realization in terms of
the physical law. Only magnetic field convergence enters. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open MeasureTheory Filter StressTensor.Joint
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ η : FieldLaw} {z : ℝ → NormalizationFactor}

theorem full_in_probe (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η) (hn : IsNonzeroLaw η) :
    IsFullScalingLimit ν p μ ∧ μ = η.map (fun φ => (probeScale η p)⁻¹ • φ) := by
  have he := UniqueCFT.full_scaling_limit_of_weak hl hn p
  have hh := UniqueCFT.eq_of_full_scaling_limit (ν := ν) he hμ
  exact ⟨hh.symm ▸ he,hh⟩

theorem physical_law (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η) (hn : IsNonzeroLaw η) :
    η = μ.map (fun φ => probeScale η p • φ) := by
  have hc : 0 < probeScale η p := (UniqueCFT.full_weak_limit_scale hl hn p).1
  rw [(full_in_probe hμ hl hn).2]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
  simp only [Function.comp_def,smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
  exact Measure.map_id.symm

end StressTensor.Lower
end
