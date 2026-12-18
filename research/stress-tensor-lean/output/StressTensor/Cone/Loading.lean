module

public import StressTensor.Cone.Mask
public import StressTensor.ParityBridge.Window

/-! Interfaces for the two limits of a regularized orbit insertion.
Loading concerns convergence of a single window in probability.
The product statement keeps only what is used by the sandwich argument. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory UniqueCFT.Transfer StressTensor.Orbit
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

def Mollifies (μ : FieldLaw) (seed : Seed) (d : Fin 4) (R : ℝ) (f : Point 2 → ℝ)
    (J : TemperedField → ℝ) : Prop :=
  ∀ (s : ℕ → ℝ) (hs : ∀ i, 0 < s i), Tendsto s atTop (𝓝 0) →
    TendstoInMeasure μ.toMeasure (fun i => smoothSum seed (s i) (hs i) d R f) atTop J

def Loading (r : Realization ν p a μ) (seed : Seed) : Prop :=
  ∀ ⦃d R f⦄, Window d R f → ∃ J, Observed r J ∧ Mollifies μ seed d R f J

def Products (μ : FieldLaw) (seed : Seed) : Prop :=
  ∀ {k : ℕ} {d : Fin k → Fin 4} {R : ℝ} {f : Fin k → Point 2 → ℝ}
    {J : Fin k → TemperedField → ℝ}, 0 < R → (∀ i, Window (d i) R (f i)) →
    (∀ i, Mollifies μ seed (d i) R (f i) (J i)) →
    MemLp (fun ω => ∏ i, J i ω) 2 μ.toMeasure ∧
    ∀ (s : ℕ → ℝ) (hs : ∀ i, 0 < s i), Tendsto s atTop (𝓝 0) →
      ∀ u : TemperedField → ℝ, AEStronglyMeasurable u μ.toMeasure →
      (∃ B : ℝ, ∀ᵐ ω ∂μ.toMeasure, |u ω| ≤ B) →
      Tendsto (fun n => ∫ ω, u ω * ∏ i, smoothSum seed (s n) (hs n) (d i) R (f i) ω ∂μ.toMeasure)
        atTop (𝓝 (∫ ω, u ω * ∏ i, J i ω ∂μ.toMeasure))

end StressTensor.Cone
end
