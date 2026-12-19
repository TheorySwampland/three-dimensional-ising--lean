module

public import StressTensor.IsingIII.WardCharge.Mixed
import StressTensor.IsingIII.WardCharge.Enclosed
import StressTensor.IsingIII.WardCharge.Induction

/-! Local dilation charges for the same stress realization. The enclosed
magnetic pair gives weight three, and successive exterior pair limits
adjoin arbitrary stress spectators. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge

open QFTInfra.Foundation Filter MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.WardCharge
open scoped Topology

/-- The stress enclosed by a compact dilation has weight three for every
polarization and every separated mixed background. -/
theorem stress_dilation_charge (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} (p : Point 2) (x : Config 2 k) (y : Config 2 m)
    (hs : IsSeparated (Fin.cons p x) y) (A : Fin k → Tensor) (B : Tensor)
    (χ : RealTest) (hχ : IsCutoff χ p x y) :
    Integrable (integrand T.kernel (Fin.cons p x) y (Fin.cons B A) χ p) volume ∧
    (∫ u, integrand T.kernel (Fin.cons p x) y (Fin.cons B A) χ p u) =
      3 * T.kernel (k + 1) m (Fin.cons p x) y (Fin.cons B A) := by
  obtain ⟨c,hc,hU⟩ := calibrated_pair h ⟨hD,hF⟩ hC hT
  have hw := separated_window hs ((constantNear_zero hχ.2.2.1).cons hχ.2.1)
    (constantNear_zero hχ.2.2.2) p
  refine ⟨integrand_integrable hT.smooth hχ.1 hw _, ?_⟩
  exact stress_induction hT hU hc (fun {_} => enclosed_stress hT hU hc) hs A B χ hχ

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge
