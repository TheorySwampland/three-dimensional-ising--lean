module

public import StressTensor.IsingIII.Fluctuation.Block
public import NonzeroQFT.FreeState
public import QFTModel.Ising3D.Definition
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! A free-box average of a continuous observable converges to its
expectation in the given critical state. -/

@[expose] public section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (freeBoxLaw freeBoxMass freeBoxMass_nonneg extendBoxConfig)
open scoped Topology

theorem free_tendsto (ν : CriticalState) (F : SpinConfiguration → ℝ) (hF : Continuous F) :
    Tendsto (fun r => Fluctuation.avg (freeBoxMass (r := r) criticalBeta)
      (fun σ => F (extendBoxConfig σ))) atTop (𝓝 (∫ σ, F σ ∂ν.val.toMeasure)) := by
  have ht : Tendsto (freeBoxLaw criticalBeta) atTop (𝓝 ν.val) :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.tendsto_freeBoxLaw ν.property
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
    (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)
  refine hi.congr fun r => ?_
  change (∫ σ, F σ ∂Measure.sum (fun τ :
      ConstructiveQFT.Model.Ising3D.ScalingLimit.BoxConfig r =>
    ENNReal.ofReal (freeBoxMass criticalBeta τ) • Measure.dirac (extendBoxConfig τ))) = _
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  simp only [ENNReal.toReal_ofReal (freeBoxMass_nonneg criticalBeta r _), smul_eq_mul,
    Fluctuation.avg]

end StressTensor.IsingIII.Score.Sparse
