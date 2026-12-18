module

public import StressTensor.Contact.Dyadic
public import StressTensor.Agreement.Construction

/-! One stress with arbitrary overlapping magnetic windows. An inverse-cube
decay of the shell prediction and the fixed-template point limits suffice.
The translation response and the spin-two transformation laws are separate
claims about this same insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ} {K : MixedKernel}

/-- The norm estimate controls all contacts, with constants independent
of the origin and physical mesh. -/
theorem dyadic (h : IsMagneticCFTLimit ν z μ R Δ) (hb : PredictionBound ν ℓ) :
    Agreement.DyadicBound ν z ℓ :=
  Agreement.dyadic_of_centered (centered_bound h hb)

theorem removal (h : IsMagneticCFTLimit ν z μ R Δ) (hb : PredictionBound ν ℓ) :
    Agreement.NearRemoval ν z ℓ :=
  Agreement.dyadic_removal (dyadic h hb)

/-- Realization of the overlap, separated agreement, and trace clauses
in the exact language of the challenge. -/
theorem realize (h : IsMagneticCFTLimit ν z μ R Δ)
    (hK : HasSeparatedLimit ν z ℓ K) (hb : PredictionBound ν ℓ) :
    HasSmearedLimit ν z ℓ (Agreement.insertion K) ∧
    AgreesAtSeparation (Agreement.insertion K) ∧
    IsTracelessWithContacts (Agreement.insertion K) :=
  Agreement.construct h hK hb (dyadic h hb)

/-- A power estimate for the integral over any removed cubical
neighborhood, after taking the mesh limit. -/
theorem exterior_error (h : IsMagneticCFTLimit ν z μ R Δ)
    (hK : HasSeparatedLimit ν z ℓ K) (hb : PredictionBound ν ℓ)
    {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}
    (hH : IsTensorTest H) (hf : IsCompactFamily f) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      |(Agreement.insertion K).smeared m H f -
        ∫ p in Agreement.outside ρ, Agreement.integrand K H f p| ≤ B * ρ^η :=
  Agreement.exterior_error (Agreement.exterior_of_prediction h hb hK) (dyadic h hb) hH hf

end StressTensor.Contact
end
