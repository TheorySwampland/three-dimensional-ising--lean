module

public import UniqueCFT.Lattice.Report.Lift.Definition

/-! A single sequence of microscopic instruments records every
finite table jointly with every bounded continuous field test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped BoundedContinuousFunction Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}

def Mixed (s : ℕ → ℕ) (W : ∀ k, Allowed P (s k))
    (μ : FieldLaw) (K : Kernel P.menu.A) : Prop :=
  ∀ (S : Finset Site) (x : Site → P.menu.A) (F : TemperedField →ᵇ ℝ),
    Tendsto (fun k => ∫ σ, F (normalizedMagnetization ν p (s k:ℝ)⁻¹ σ) *
      Instrument.likelihood (W k).copies S x σ ∂ν.val.toMeasure) atTop
      (𝓝 (∫ X, F X * record K S x X ∂μ.toMeasure))

def Realized (P : Protocol ν p) (μ : FieldLaw) (K : Kernel P.menu.A) : Prop :=
  ∃ (s : ℕ → ℕ) (W : ∀ k, Allowed P (s k)), Tendsto s atTop atTop ∧
    IsSubsequentialScalingLimit ν p (fun k => (s k:ℝ)⁻¹) μ ∧ Mixed s W μ K

structure Fixed (P : Protocol ν p) (i : P.menu.I) (μ : FieldLaw)
    (n : ℕ) (hn : 0 < n) (Δ : ℝ) (K : Kernel P.menu.A) : Prop where
  support : ∃ r : ℝ, 0 < r ∧ r < P.menu.radius i ∧ Local K r
  lower : Floor K P.menu.floor
  flip : Parity K P.menu.flip
  realized : Realized P μ K
  fixed : ∃ α : ℝ, ∀ᵐ X ∂μ.toMeasure,
    (product K n (fine n hn Δ X)).bind ((P.menu.rule i).block n α P.menu.mark) = K X

end UniqueCFT.Report.Lift
end
