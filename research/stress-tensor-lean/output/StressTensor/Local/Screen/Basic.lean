module

public import StressTensor.Affine.Signal
public import StressTensor.Local.Integral
public import UniqueCFT.Lattice.Mixing.Test
public import UniqueCFT.Observation.Entropy.Sum

/-! One random relative bound works simultaneously for all inner events
and arbitrary signed exterior spin readings, under the original free
critical state. The report may be pure noise on a subset of its sites. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing UniqueCFT.Observation

def likelihood (D : Finset Site) (b : Site → ℝ) (y : Affine.Space D) (σ : SpinConfiguration) : ℝ :=
  Gaussian.kernel (Affine.rawSignal D b σ) y

/-- Relative error in the unnormalized posterior covariance. -/
def RelativeBound (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (I T : Finset Site) (d : Affine.Space D → ℝ) : Prop :=
  ∀ (y : Affine.Space D) (F G : SpinConfiguration → ℝ),
    SpinLocal I F → SpinLocal T G → (∀ σ, 0 ≤ F σ) →
    let L := likelihood D b y
    |(∫ σ, (F σ * G σ) * L σ ∂ν.val.toMeasure) * (∫ σ, L σ ∂ν.val.toMeasure) -
      (∫ σ, F σ * L σ ∂ν.val.toMeasure) * (∫ σ, G σ * L σ ∂ν.val.toMeasure)| ≤
      d y * (∫ σ, F σ * L σ ∂ν.val.toMeasure) * (∫ σ, |G σ| * L σ ∂ν.val.toMeasure)

/-- The report is sampled at the actual Ising prior and actual signal level. -/
def Screened (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (I T : Finset Site) (ε : ℝ) : Prop :=
  ∃ d : Affine.Space D → ℝ, (∀ y, 0 ≤ d y) ∧
    L2Bound (reportLaw (Affine.prior ν D) (Affine.signal D b)) d ε ∧
    RelativeBound ν D b I T d

end StressTensor.Local.Screen
end
