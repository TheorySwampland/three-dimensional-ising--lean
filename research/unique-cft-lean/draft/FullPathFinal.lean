module

public import UniqueCFT.Conformal.Deformation.PathComplete
public import UniqueCFT.Conformal.ObservationBoundReduction
import UniqueCFT.Lattice.TwoPoint.Full

/-! On a scale-covariant subsequential limit the path estimates for the
critical lattice imply the full conformal law for its separated kernels.
No uniqueness or a priori normalization of the two-point coefficient
is needed here. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {K : CorrelationKernel} {a : ℕ → ℝ}

namespace Observation.Spin

open Deformation

/-- One fixed spatial refinement works for every sufficiently thin
window. After fixing the loss, the integer and coefficient are
independent of the screening order, test and microscopic grid. -/
theorem uniform_path_bounds
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) (f : RealTest) :
    UniformPathBounds ν p μ Δ f := by
  obtain ⟨hlo, hhi⟩ := TwoPoint.strict_dimension_bounds (ν := ν) hμ hs hK
  intro δ hδ hδ' j _
  have hd : δ < 1 := hδ'.trans (by norm_num)
  obtain ⟨q⟩ := pathParameter_exists ν K δ
  refine ⟨refinementCount q.k, q.cost, q.count_pos.le, q.cost_nonneg hd,
    0, refinementThreshold q.k, q.threshold_pos, ?_⟩
  intro s hcal _ _ _ _ _ _ hl hm _ G hg
  have he := hcal.loss
  subst δ
  exact (hg.stepBounds (truncatedFamily s G.N G.K Δ f) q hs hK hlo.le
    (by linarith) hδ hd hl hm).pathBounds

end Observation.Spin

/-- Every scale-covariant subsequential scaling limit of the critical
three-dimensional Ising magnetization has conformally covariant
separated correlations, at the very same scaling dimension. -/
theorem conformal_of_scale_limit
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K :=
  Observation.Spin.conformal_of_path_bounds (ν := ν) hμ hs hK
    (fun f _ _ => Observation.Spin.uniform_path_bounds (ν := ν) hμ hs hK f)

end UniqueCFT
end
