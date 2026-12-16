module

public import UniqueCFT.Lattice.Transfer.DiskProxy
public import UniqueCFT.Lattice.Strip.Window.Single.Chart

/-!
# A common local representative for two-sided plane matrix elements

Both exterior readings are indexed on the positive side. The second
reading is reflected before taking the expectation. The errors are
measured using the reflection pairing of each prediction residual.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Mixing StripWindow
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open scoped Matrix.Norms.L2Operator

variable {S V : Finset PlaneSite}

def planeFunction (f : Pattern V → ℝ) (σ : SpinConfiguration) : ℝ :=
  f (readPattern V (planeRead σ))

def reflectSpin (σ : SpinConfiguration) : SpinConfiguration :=
  fun i => σ (reflectSite 0 i)

def reflectedError (ν : CriticalState) (F f : SpinConfiguration → ℝ) : ℝ :=
  Real.sqrt (∫ σ, (F σ - f σ) * (F (reflectSpin σ) - f σ) ∂ν.val.toMeasure)

def TwoSided (ν : CriticalState) (hs : S ⊆ V)
    (X : Matrix (Pattern S) (Pattern S) ℝ)
    (A : Finset Site) (D : Site → Prop) (C K ε : ℝ) : Prop :=
  ∃ W : SpinConfiguration → ℝ, SpinLocal A W ∧ (∀ σ, |W σ| ≤ C*K) ∧
    ∀ (T H : Finset Site), (∀ i ∈ T, D i) → (∀ j ∈ H, D j) →
    ∀ F G : SpinConfiguration → ℝ, SpinLocal T F → SpinLocal H G →
    (∀ σ, |F σ| ≤ 1) → (∀ σ, |G σ| ≤ 1) →
    ∀ f g : Pattern V → ℝ, (∀ u, |f u| ≤ 1) → (∀ u, |g u| ≤ 1) →
    |(∫ σ, F σ * W σ * G (reflectSpin σ) ∂ν.val.toMeasure) -
      ∫ σ, planeFunction f σ * planeFunction (Single.act ν hs X g) σ ∂ν.val.toMeasure| ≤
        K * (reflectedError ν F (planeFunction f) + reflectedError ν G (planeFunction g)) + ε

end UniqueCFT.Transfer
end
