module

public import StressTensor.IsingIII.WardCharge.Spectator
import StressTensor.IsingIII.OPE.Uniform
import StressTensor.Measurement.Axis

/-! The magnetic dilation charge for the same calibrated realization as
the compact pair law, with arbitrary separated stress spectators. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {R : WightmanFamily 2}

/-- The magnetic dimension is strictly positive, so the coefficient of
the calibrated pair law can be cancelled in the charge comparison. -/
theorem calibrated_pair (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ c : ℝ, c ≠ 0 ∧ UniformFusion Δ T.kernel c := by
  refine ⟨-(3 * Δ) / (8 * Real.pi * C), ?_, ?_⟩
  · have hΔ := Measurement.dimension_pos h
    exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  intro k m
  exact OPE.tendsto_uniformlyOn_pair h hℓ hC hT

end StressTensor.IsingIII.WardCharge
end

namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge

open QFTInfra.Foundation Filter MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.WardCharge
open scoped Topology

/-- A marked magnetization carries its dimension in every separated
mixed product. -/
theorem mixed_magnetic_dilation_charge (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} (p : Point 2) (x : Config 2 k) (y : Config 2 m)
    (hs : IsSeparated x (Fin.cons p y)) (A : Fin k → Tensor)
    (χ : RealTest) (hχ : IsCutoff χ p x y) :
    Integrable (integrand T.kernel x (Fin.cons p y) A χ p) volume ∧
    (∫ u, integrand T.kernel x (Fin.cons p y) A χ p u) =
      Δ * T.kernel k (m + 1) x (Fin.cons p y) A := by
  obtain ⟨c,hc,hU⟩ := calibrated_pair h ⟨hD,hF⟩ hC hT
  have hm := marked_head hχ
  have hw := separated_window hs (constantNear_zero hχ.2.2.1) hm.constantNear p
  exact ⟨integrand_integrable hT.smooth hχ.1 hw A,
    mixed_marked hT hU hc hs hχ.1 hχ.2.2.1 hm A⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge
