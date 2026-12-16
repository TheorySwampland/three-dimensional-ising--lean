import UniqueCFT.Conformal.ObservationBoundPath

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT

#print axioms UniqueCFT.Observation.Deformation.pathParameter_exists
#print axioms UniqueCFT.Observation.Deformation.PatchStep.box_log_change
#print axioms UniqueCFT.Observation.Deformation.SpatialPath.step_of_stage
#print axioms UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.chartStep
#print axioms UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds.stepBounds
#print axioms UniqueCFT.Observation.Spin.uniform_path_bounds
#print axioms UniqueCFT.Observation.Spin.exists_screening
#print axioms UniqueCFT.conformal_of_scale_limit

example (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ)
    (μ : FieldLaw) (Δ : ℝ) (K : CorrelationKernel)
    (h : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) : IsConformallyCovariant Δ K :=
  conformal_of_scale_limit (ν := ν) h hs hK
