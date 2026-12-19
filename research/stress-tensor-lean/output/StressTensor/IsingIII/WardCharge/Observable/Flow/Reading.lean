module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Definition
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Definition

/-! A local conformal flow on magnetic observations. The spatial maps
act on tests by inverse transport. Only the inner observations are
required to retain their probability law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow.Reading

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open ConformalCharge
open ConformalCharge.Observable (localField Represents)
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped ContDiff

/-- Smooth inverse motion. The velocity is the full conformal generator
throughout the moving window and is cut off before reaching the exterior. -/
structure IsInverseFlow (g : Generator) (χ : RealTest) (r δ : ℝ)
    (Φ : ℝ → Point 2 ≃ₜ Point 2) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => Φ z.1 z.2)
  inverse : ∀ t, ContDiff ℝ ∞ (Φ t).symm
  zero : ∀ x, Φ 0 x = x
  add : ∀ t s : ℝ, |t| + |s| < δ → ∀ x, Φ (t + s) x = Φ t (Φ s x)
  fixed : ∀ t x, 3 * r ≤ radius x → Φ t x = x
  transport : ∀ t, |t| < δ → ∀ x, radius x ≤ r → radius ((Φ t).symm x) < 2 * r
  equation : ∀ t, |t| < δ → ∀ x,
    HasDerivAt (fun s => Φ s x) (-(χ (Φ t x) • velocity g (Φ t x))) t
  interior : ∀ t, |t| < δ → ∀ x, radius x ≤ 2 * r →
    HasDerivAt (fun s => Φ s x) (-velocity g (Φ t x)) t

/-- The field transformation is determined on every compact test by
the Jacobian of the inverse motion and the magnetic scaling dimension. -/
def Reads (Δ : ℝ) (Φ : ℝ → Point 2 ≃ₜ Point 2)
    (P : ℝ → TemperedField →L[ℝ] TemperedField) : Prop :=
  (∀ φ, P 0 φ = φ) ∧
  ∀ (t : ℝ) (f : RealTest), HasCompactSupport ⇑f → ∃ u : RealTest,
    HasCompactSupport ⇑u ∧
    (∀ x, u x = |(fderiv ℝ (Φ t) x).det| ^ (1 - Δ / 3) * f (Φ t x)) ∧
    ∀ φ, P t φ f = φ u

/-- Every inner event is carried into the larger ball with its probability
unchanged. The exterior observation stays in the original coordinates. -/
def LocalLaw (μ : FieldLaw) (r δ : ℝ) (P : ℝ → TemperedField →L[ℝ] TemperedField) : Prop :=
  ∀ t, |t| < δ →
    Measurable[localField {x | radius x < 2 * r}, localField {x | radius x < r}] (P t) ∧
    ∀ E : Set TemperedField, MeasurableSet[localField {x | radius x < r}] E →
      μ.toMeasure (P t ⁻¹' E) = μ.toMeasure E

/-- A single bounded annular insertion differentiates all integrable
pairings at every time in the same interval. -/
def WeakFlow (μ : FieldLaw) (r δ : ℝ) (P : ℝ → TemperedField →L[ℝ] TemperedField)
    (Z : TemperedField → ℝ) : Prop :=
  ∀ F G : TemperedField → ℝ,
    Measurable[localField {x | radius x < r}] F →
    Measurable[localField {x | 4 * r < radius x}] G →
    Integrable F μ.toMeasure → Integrable G μ.toMeasure →
    ∀ t : ℝ, |t| < δ →
    Integrable (fun φ => F (P t φ) * G φ) μ.toMeasure ∧
    Integrable (fun φ => F (P t φ) * Z φ * G φ) μ.toMeasure ∧
    HasDerivAt (fun s : ℝ => ∫ φ, F (P s φ) * G φ ∂μ.toMeasure)
      (∫ φ, F (P t φ) * Z φ * G φ ∂μ.toMeasure) t

/-- The cutoff depends only on the ball and the model. For a fixed
generator all times and all observations share the same representative. -/
def ConformalWard (μ : FieldLaw) (Δ : ℝ) (T : StressInsertion) (r : ℝ) : Prop :=
  ∃ χ : RealTest, HasCompactSupport ⇑χ ∧
    (∀ x, radius x ≤ 2 * r → χ x = 1) ∧ (∀ x, 3 * r ≤ radius x → χ x = 0) ∧
    ∀ g : Generator, ∃ (Z : TemperedField → ℝ) (δ : ℝ)
      (Φ : ℝ → Point 2 ≃ₜ Point 2) (P : ℝ → TemperedField →L[ℝ] TemperedField),
      0 < δ ∧ IsInverseFlow g χ r δ Φ ∧ Reads Δ Φ P ∧ LocalLaw μ r δ P ∧
      Represents μ T r (strainWindow g χ) Z ∧ WeakFlow μ r δ P Z

def Statement : Prop :=
  ∀ (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (_ : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (_ : 0 < ℓ.1) (_ : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (_ : 0 < C) (_ : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (r : ℝ), 0 < r → ConformalWard μ Δ T r

end StressTensor.IsingIII.WardCharge.Observable.Flow.Reading
end
