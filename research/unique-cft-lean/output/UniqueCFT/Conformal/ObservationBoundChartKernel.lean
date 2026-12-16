module

public import UniqueCFT.Conformal.ObservationBoundChartGeometry
public import UniqueCFT.Observation.MaskKernel
import NonzeroQFT.AngularVolume

/-! The limiting weighted moment kernels for the full model restricted
to one window and the exact local model agree there. This comparison
uses only the similarity law of the tangent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Tiling
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)

/-- The first three chart slots are the physical recenterings of the
three global parameters. -/
theorem chartParameter_global (c : G.CellIndex) (j : Fin 3) :
    G.chartParameter c j.castSucc.castSucc =
      specialMap (G.centerAt c) (timeParameter (signedStep s.h j)) := by
  fin_cases j
  · change (0 : Point 2) = specialMap (G.centerAt c) (timeParameter 0)
    simp [timeParameter, specialMap, sqLength]
  · rfl
  · change specialMap (G.centerAt c) (-timeParameter s.h) =
      specialMap (G.centerAt c) (timeParameter (-s.h))
    rw [timeParameter, timeParameter, neg_smul]

/-- Weighted n-point kernel of the global deformation, with a spatial
dose that may include any of the deterministic masks. -/
def globalMomentKernel (s : Scale) (Δ : ℝ) (K : CorrelationKernel) (j : Fin 3)
    (dose : Point 2 → ℝ) (n : ℕ) (x : Config 2 n) : ℝ :=
  let b := timeParameter (signedStep s.h j)
  (∏ i, dose (x i) * specialDenom b (x i) ^ (-Δ)) * K n (specialMap b ∘ x)

/-- The analogous weighted n-point kernel in the local chart. -/
def chartMomentKernel (K : CorrelationKernel) (c : G.CellIndex) (j : Fin 5)
    (dose : Point 2 → ℝ) (n : ℕ) (x : Config 2 n) : ℝ :=
  let z := G.centerAt c
  let b := G.chartParameter c j
  (∏ i, dose (x i) * centeredDenom z b (x i) ^ (-Δ)) * K n (centeredMap z b ∘ x)

namespace ChartBounds

variable {G : AlignedGrid ν p μ Δ f s} (hg : G.ChartBounds) {K : CorrelationKernel}

include hg

/-- At every separated configuration in the box the scalar factors
cancel the constant similarity factor exactly. -/
theorem momentKernel_eq (hs : SimilarityCovariant Δ K)
    (c : G.CellIndex) (j : Fin 3) (dose : Point 2 → ℝ) {n : ℕ} {x : Config 2 n}
    (hx : Function.Injective x) (hw : ∀ i, x i ∈ G.chartWindow c) :
    globalMomentKernel s Δ K j dose n x =
      G.chartMomentKernel K c j.castSucc.castSucc dose n x := by
  have hz := G.regular.regular j (G.centerAt c)
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact G.centerAt_le c))
  have hr (i : Fin n) :
      0 < centeredDenom (G.centerAt c) (G.chartParameter c j.castSucc.castSucc) (x i) :=
    lt_of_lt_of_le (by norm_num) (hg.regular c _ (hw i)).1
  simp_rw [G.chartParameter_global] at hr
  unfold globalMomentKernel chartMomentKernel
  rw [G.chartParameter_global]
  exact weighted_kernel_centered hs hz hx hr (fun i => dose (x i))

/-- Coincidence sets have product volume zero. No prescription for the
point kernel on collisions enters the likelihood comparison. -/
theorem momentKernel_ae_eq (hs : SimilarityCovariant Δ K)
    (c : G.CellIndex) (j : Fin 3) (dose : Point 2 → ℝ) (n : ℕ) :
    globalMomentKernel s Δ K j dose n
      =ᵐ[Measure.pi (fun _ : Fin n => volume.restrict (G.chartWindow c))]
    G.chartMomentKernel K c j.castSucc.castSucc dose n := by
  rw [← Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure (Point 2)))
    (fun _ => G.chartWindow c)]
  filter_upwards [ae_restrict_of_ae (ae_injective_config n),
    ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_cellWindow G.N G.M c))]
    with x hx hw
  exact hg.momentKernel_eq hs c j dose hx (fun i => hw i (Set.mem_univ i))

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
