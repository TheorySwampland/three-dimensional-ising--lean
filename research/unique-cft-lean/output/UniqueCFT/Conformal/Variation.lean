module

public import UniqueCFT.Conformal.VariationLimit
public import UniqueCFT.Conformal.Characteristic
import UniqueCFT.Field.TwoPoint

/-! For the same subsequential lattice limit, first variations of the
cosine functional imply Ward identities at every order. -/

@[expose] public section
namespace UniqueCFT

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {Δ : ℝ}

theorem nonneg_field_pairs (hμ : IsSubsequentialScalingLimit ν p a μ) :
    NonnegFieldPairs μ := by
  intro u v hu hv
  have h : ∀ i x, 0 ≤ ![u, v] i x := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
  simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    mixed_moment_nonneg hμ ![u, v] h

/-- Only a sequence of steps for each compact test is needed. All
integrability and second-moment estimates come from the same lattice law. -/
theorem VanishingCosineVariation.characteristic_ward
    (h : VanishingCosineVariation Δ μ) (hμ : IsSubsequentialScalingLimit ν p a μ) :
    CharacteristicTimeWard Δ μ :=
  h.characteristic_ward_of_pairs (integrable_field_products hμ) (nonneg_field_pairs hμ)

theorem vanishingCosineVariation_iff (Δ : ℝ) (hμ : IsSubsequentialScalingLimit ν p a μ) :
    VanishingCosineVariation Δ μ ↔ CharacteristicTimeWard Δ μ :=
  vanishingCosineVariation_iff_of_pairs Δ (integrable_field_products hμ) (nonneg_field_pairs hμ)

theorem VanishingCosineVariation.smeared
    (h : VanishingCosineVariation Δ μ) (hμ : IsSubsequentialScalingLimit ν p a μ) :
    SmearedTimeWard Δ μ :=
  (h.characteristic_ward hμ).smeared hμ

end UniqueCFT
