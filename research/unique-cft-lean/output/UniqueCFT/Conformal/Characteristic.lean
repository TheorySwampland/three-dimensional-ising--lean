module

public import UniqueCFT.Conformal.CharacteristicPolarization
import UniqueCFT.Field.MomentDeterminationPositive
import IsingI.Moments

/-! From first variations of the characteristic functional to Ward identities
for all mixed moments of the original Ising weak limit. -/

@[expose] public section
namespace UniqueCFT

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {Δ : ℝ} {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}

/-- All moments are integrable in the given mesh units. -/
theorem integrable_field_products (hμ : IsSubsequentialScalingLimit ν p a μ) :
    IntegrableFieldProducts μ :=
  fun n f => ((IsingI.mixed_moments_converge ν p a μ hμ).1 n f).1

/-- The differentiated characteristic identity holds even for overlapping
test supports. Odd orders vanish by the lattice spin symmetry. -/
theorem CharacteristicTimeWard.moment (h : CharacteristicTimeWard Δ μ)
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    {n : ℕ} (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport (⇑(f i)))
    (g : Fin n → RealTest) (hg : ∀ i x, g i x = timeWardVariation Δ (f i) x) :
    ∑ i, mixedMoment μ (Function.update f i (g i)) = 0 := by
  rcases Nat.even_or_odd n with hn | hn
  · exact h.even_moment (integrable_field_products hμ) hn f hf g hg
  · exact Finset.sum_eq_zero fun i _ => mixedMoment_eq_zero_of_odd hμ hn _

/-- The source identity implies the distributional Ward equations used
to recover the time-directed scalar Ward identity at separated points. -/
theorem CharacteristicTimeWard.smeared (h : CharacteristicTimeWard Δ μ)
    (hμ : IsSubsequentialScalingLimit ν p a μ) : SmearedTimeWard Δ μ :=
  fun _ f hf _ g hg => h.moment hμ f hf g hg

end UniqueCFT
