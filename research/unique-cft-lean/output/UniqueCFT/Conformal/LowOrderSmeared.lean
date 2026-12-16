module

public import UniqueCFT.Conformal.LowOrder
public import UniqueCFT.Conformal.Distribution

/-! A formulation of the remaining Ward equations using only the field law
and test functions in even degrees four and above. -/

@[expose] public section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ}

/-- Moment identities on separated products in higher even orders. -/
def HigherEvenSmearedTimeWard (Δ : ℝ) (μ : FieldLaw) : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → SmearedTimeWardAt Δ μ n

/-- Each higher even moment identity is equivalent to its pointwise version. -/
theorem higher_even_smeared_time_ward_iff (hK : RepresentsSeparatedMoments μ K) :
    HigherEvenSmearedTimeWard Δ μ ↔ HigherEvenTimeWardIdentity Δ K :=
  ⟨fun h n hn he => (smearedTimeWardAt_iff_pointwise hK Δ n).mp (h n hn he),
   fun h n hn he => (smearedTimeWardAt_iff_pointwise hK Δ n).mpr (h n hn he)⟩

/-- Spin reversal and similarity recover all omitted orders. -/
theorem HigherEvenSmearedTimeWard.smeared_time_ward (h : HigherEvenSmearedTimeWard Δ μ)
    (hf : SpinFlipInvariant μ) (hK : RepresentsSeparatedMoments μ K)
    (hs : SimilarityCovariant Δ K) : SmearedTimeWard Δ μ :=
  (((higher_even_smeared_time_ward_iff hK).mp h).time_ward hf hK hs).smeared hK

/-- On a scale-covariant critical limit the higher even smeared equations
characterize the full scalar conformal transformation law. -/
theorem conformal_iff_higher_even_smeared_time_ward
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K ↔ HigherEvenSmearedTimeWard Δ μ :=
  (conformal_iff_higher_even_time_ward hμ hs hK).trans (higher_even_smeared_time_ward_iff hK).symm

end UniqueCFT
