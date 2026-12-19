module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface.Definition
import StressTensor.IsingIII.WardCharge.Surface.Layer
import StressTensor.IsingIII.WardCharge.Surface.Continuity
import StressTensor.IsingIII.WardCharge.Surface.Profile

/-! Euclidean spheres without insertions on their boundary. A compact
radial transition has derivative of total mass minus one. The angular
area and the square radius give the unnormalized outward flux. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface

open QFTInfra.Foundation MeasureTheory Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.WardCharge.Surface
  (sphere_regular layer_reading tendsto_edge_of_integrable radialFlux)
open scoped Topology

/-- The negative outward flux on a Euclidean sphere reads the conformal
action on precisely those insertions lying strictly inside. -/
theorem sphere_conformal_charge (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} (x : Config 2 k) (y : Config 2 m) (hs : IsSeparated x y)
    (A : Fin k → Tensor) (g : Generator) (o : Point 2) (r : ℝ) (hr : 0 < r)
    (hx : ∀ i, radius (x i - o) ≠ r) (hy : ∀ j, radius (y j - o) ≠ r) :
    Integrable (sphereFlux T.kernel x y A g o r) area ∧
    -(r ^ 2 * ∫ w, sphereFlux T.kernel x y A g o r w ∂area) =
      enclosed Δ T.kernel x y A g (inside o r) := by
  obtain ⟨hi,hf⟩ := sphere_regular hT.smooth hs A g o hr hx hy
  have hshell := layer_reading h ⟨hD,hF⟩ hC hT hs A g o hr hx hy
  have ht := tendsto_edge_of_integrable (F := radialFlux T.kernel x y A g o)
    hr hf.self_of_nhds (hshell.mono fun _ hε => hε.1)
  exact ⟨hi, tendsto_nhds_unique (ht.congr' (hshell.mono fun _ hε => hε.2)) tendsto_const_nhds⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface
