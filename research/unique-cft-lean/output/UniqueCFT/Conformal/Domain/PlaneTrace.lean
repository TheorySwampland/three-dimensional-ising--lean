module

public import UniqueCFT.Conformal.Domain.PlaneField
public import UniqueCFT.Entropy.Transfer.GermField

/-! Positive-time representatives of time-zero readings. The same
sequence of scalar mollifiers can be used for every translated slice.
Their strictly positive supports permit insertion into ordered OS words. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Filter Set
open scoped Topology ContDiff

variable {μ : FieldLaw}

/-- One-sided approximation to a unit point mass in the time variable. -/
structure Profile where
  ρ : ℕ → ℝ → ℝ
  smooth : ∀ n, ContDiff ℝ ∞ (ρ n)
  compact : ∀ n, HasCompactSupport (ρ n)
  support : ∀ n, tsupport (ρ n) ⊆ Ioo 0 (HeatField.scale n)
  nonneg : ∀ n s, 0 ≤ ρ n s
  mass : ∀ n, ∫ s, ρ n s = 1

/-- Freeze the time argument of the spacetime test at s. The sharp
reading is obtained in the ambient L² space, on the positive side. -/
structure Trace (F : Reading Coupling.globalGerm μ.toMeasure) where
  profile : Profile
  approx : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) → ∀ s : ℝ,
    ∃ g : ℕ → RealTest,
      (∀ n, HasCompactSupport (g n : Point 2 → ℝ)) ∧
      (∀ n x, g n x = profile.ρ n (x 0) * f (x + (s - x 0) • time)) ∧
      ∃ ξ : ℕ → Lp ℝ 2 μ.toMeasure,
        (∀ n, (ξ n : TemperedField → ℝ) =ᵐ[μ.toMeasure] fun z : TemperedField => z (g n)) ∧
        Tendsto ξ atTop (𝓝 (F.value f s))

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
