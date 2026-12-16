module

public import UniqueCFT.Conformal.Deformation.PathBounds
public import UniqueCFT.Conformal.Deformation.PathStage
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
window. Its integer and coefficient are chosen before the loss order,
test space, and microscopic grids are instantiated. -/
theorem uniform_path_bounds
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) (f : RealTest)
    (hstep : ∀ {s : Scale} {G : AlignedGrid ν p μ Δ f s} (hg : G.ChartBounds)
      (q : PathParameter ν K s.δ), IsScaleCovariant μ Δ → RepresentsSeparatedMoments μ K →
      1/2 ≤ Δ → Δ ≤ 1 → 0 < s.δ → s.δ < 1 →
      ∀ (hl : s.N * s.L * s.h < refinementThreshold q.k)
        (hm : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold q.k),
        hg.StepBounds (truncatedFamily s G.N G.K Δ f) q.k q.cost q.eight hl hm) :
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
  exact (hstep hg q hs hK hlo.le (by linarith) hδ hd hl hm).pathBounds

end Observation.Spin
end UniqueCFT
end
