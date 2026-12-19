module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair.Definition
import StressTensor.IsingIII.OPE.Uniform
import StressTensor.IsingIII.OPE.Average

/-! The same scale works for every averaging law on the sphere whose
second moment is one third of the identity. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair.Angular

open QFTInfra.Foundation Filter MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.OPE
open scoped Topology

/-- Subtracting the mean pair leaves the stress in direction e.
Uniformity includes all separated backgrounds in the compact family. -/
theorem uniform_angular_stress_limit (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} (S : Set (Point 2 × Config 2 k × Config 2 m × (Fin k → Tensor)))
    (hc : IsCompact S)
    (hs : ∀ p x y A, (p, x, y, A) ∈ S → IsSeparated (Fin.cons p x) y)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p x y A, (p, x, y, A) ∈ S →
      ∀ e : Point 2, radius e = 1 → ∀ ω : Measure (Point 2), IsProbabilityMeasure ω →
        (∀ᵐ f ∂ω, radius f = 1) →
        (∀ i j : Fin 3, (∫ f, f i * f j ∂ω) = if i = j then (1 : ℝ) / 3 else 0) →
        Integrable (fun f => normalizedPair Δ T.kernel x y A p f r) ω ∧
        |(normalizedPair Δ T.kernel x y A p e r -
            (∫ f, normalizedPair Δ T.kernel x y A p f r ∂ω)) / r ^ 3 -
          (-(3 * Δ) / (8 * Real.pi * C) * T.kernel (k + 1) m (Fin.cons p x) y
            (Fin.cons (Matrix.vecMulVec e e) A))| < ε := by
  filter_upwards [uniform_pair_estimate h ⟨hD,hF⟩ hC hT S hc hs _ (half_pos hε)]
    with r hr p x y A hq e he
  obtain ⟨hsep,hpair⟩ := hr p x y A hq
  exact angular_of_pair hT (hs p x y A hq) hsep hε (fun f hf => hpair e f he hf)

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair.Angular
