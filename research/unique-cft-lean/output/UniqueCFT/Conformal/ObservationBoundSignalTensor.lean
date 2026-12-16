module

public import UniqueCFT.Conformal.ObservationBoundSignalChart
public import UniqueCFT.Conformal.Probe.Tensor

/-! Exact spatial interpretation of the recentered tensor criterion.
The two signal families are compared only on their common physical
window, and the log contrast is evaluated on the actual masked sample. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open Observation Overlap
open scoped Topology RealInnerProductSpace

/-- The canonical profiles of any two signals in a common real L²
subspace realize all of their mixed Gram entries. -/
theorem Probe.pairing_submodule {X Ω Ω' : Type*} [MeasurableSpace X] {ρ : Measure X}
    [Fintype Ω] [Fintype Ω'] {V : Submodule ℝ (Lp ℝ 2 ρ)} (S : Ω → V) (T : Ω' → V) :
    Probe.Pairing ρ S T (fun i => (S i).val) (fun j => (T j).val) where
  integrable i j := (Lp.memLp (S i).val).integrable_mul (Lp.memLp (T j).val)
  inner i j := by
    change _ = ⟪(S i).val, (T j).val⟫
    rw [L2.inner_def]
    simp only [Real.inner_apply]

namespace Observation.Spin.AlignedGrid.ChartBounds

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
  {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
  (hg : G.ChartBounds)

/-- Squared distance between the order-k physical moment kernels on
the chart window. The profile representatives are the actual L² classes. -/
def tensorError (n : ℕ) (c : G.CellIndex) (j : Fin 3) (k : ℕ) : ℝ :=
  ∫ x : Fin k → Point 2,
    (weightedMoment (mass ν (G.sites n)) 1
      (fun τ => (hg.localSignal n c j.castSucc.castSucc τ).val) x -
     weightedMoment (mass ν (G.sites n)) 1
      (fun τ => (hg.restrictedSignal n c j τ).val) x) ^ 2
    ∂Measure.pi (fun _ => volume.restrict (G.chartWindow c))

theorem tensor_distance (n : ℕ) (c : G.CellIndex) (j : Fin 3)
    {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ (hg.localSpace n c)) (k : ℕ) :
    Mixture.momentDistanceSq (mass ν (G.sites n)) (mass ν (G.sites n))
      (hg.localSignal n c j.castSucc.castSucc) (hg.restrictedSignal n c j) b k =
        hg.tensorError n c j k :=
  (Probe.integral_distance_sq (Probe.pairing_submodule _ _) (Probe.pairing_submodule _ _)
    (Probe.pairing_submodule _ _) _ _ b k).symm

/-- Tensor convergence alone controls the chart log difference under
the input from the unchanged spins, including arbitrary deterministic masks. -/
theorem local_density_log_zero_of_tensor (c : G.CellIndex) (S : Finset G.CellIndex)
    (j : Fin 3) (ht : ∀ k, Tendsto (fun n => hg.tensorError n c j k) atTop (𝓝 0)) :
    LimL2Bound atTop (fun n => densityMeasure (stdGaussian (hg.localSpace n c))
      (hg.localMaskedDensity n c S))
      (fun n y => Real.log (hg.restrictedDensity n c j y) -
        Real.log (hg.localDensity n c j.castSucc.castSucc y)) 0 := by
  obtain ⟨_, _, hG⟩ := hg.localMasked_second c S
  refine (hg.local_boundedFamily c j.castSucc.castSucc).log_zero
    (hg.restricted_boundedFamily c j) (fun n => stdOrthonormalBasis ℝ (hg.localSpace n c)) ?_
    (Eventually.of_forall fun n => hg.localMasked_isDensity n c S) hG
  intro k
  refine (ht k).congr fun n => ?_
  exact (hg.tensor_distance n c j _ k).symm

variable {J : Type} [Finite J] (F : SpatialFamily (volume : Measure (Point 2)) J)

/-- Pull the estimate to the joint spin and noise space used for every
entry of the finite observation table. -/
theorem local_log_zero_of_tensor (c : G.CellIndex) (S : Finset G.CellIndex)
    (j : Fin 3) (ht : ∀ k, Tendsto (fun n => hg.tensorError n c j k) atTop (𝓝 0)) :
    LimL2Bound atTop (hg.jointReport F).sampleMeasure
      (fun n x =>
        let y := hg.localReadout F n c ((hg.jointReport F).maskedInput n S 0 x)
        Real.log (hg.restrictedDensity n c j y) -
          Real.log (hg.localDensity n c (Fin.castLE (show 3 ≤ 5 by decide) j) y)) 0 :=
  (hg.local_density_log_zero_of_tensor c S j ht).comp
    (Eventually.of_forall fun n => hg.measurePreserving_localMasked F n c S)

end Observation.Spin.AlignedGrid.ChartBounds
end UniqueCFT
end
