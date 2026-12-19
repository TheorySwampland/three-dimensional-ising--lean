module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface.Region.Definition
public import StressTensor.IsingIII.WardCharge.Surface.Sphere
import StressTensor.IsingIII.WardCharge.Surface.Gauss

/-! The physical flux law for arbitrary Gauss–Green regions. The
Euclidean sphere law is also exported with no geometric hypothesis. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface.Region

open QFTInfra.Foundation MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)

/-- The negative outward stress flux is the joint infinitesimal action
at all enclosed magnetic and stress insertions. -/
theorem region_conformal_charge (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} (x : Config 2 k) (y : Config 2 m) (hs : IsSeparated x y)
    (A : Fin k → Tensor) (g : Generator)
    (U : Set (Point 2)) (S : Measure (Point 2)) (N : Point 2 → Point 2)
    (hU : IsGaussRegion U S N) (hx : ∀ i, x i ∉ frontier U) (hy : ∀ j, y j ∉ frontier U) :
    Integrable (fun u => flux T.kernel x y A g u (N u)) S ∧
    -(∫ u, flux T.kernel x y A g u (N u) ∂S) =
      enclosed Δ T.kernel x y A g (U.indicator (fun _ => (1 : ℝ))) := by
  have hG : StressTensor.IsingIII.WardCharge.Surface.IsGaussRegion U S N :=
    ⟨hU.isOpen, hU.compact, hU.finite, hU.boundary, hU.measurable, hU.unit, hU.gauss⟩
  exact StressTensor.IsingIII.WardCharge.Surface.region_flux h ⟨hD,hF⟩ hC hT hs A g hG hx hy

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface.Region
