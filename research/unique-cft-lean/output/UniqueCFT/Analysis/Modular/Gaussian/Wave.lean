module

public import UniqueCFT.Analysis.Modular.Gaussian.Basic
public import UniqueCFT.Analysis.Modular.Gaussian.Morera

/-! The Gaussian waves are entire in the norm of the continuous
functional calculus, including both singular endpoints of the axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

theorem differentiable_waveMap : Differentiable ℂ waveMap := by
  refine differentiable_of_separating (fun s : Axis => ContinuousMap.evalCLM ℂ (M := ℂ) s)
    (fun _ _ h => ContinuousMap.ext h) continuous_waveMap ?_
  intro s
  change Differentiable ℂ (fun z => wave z s.val)
  unfold wave Contour.phi
  fun_prop

end UniqueCFT.Modular
end
