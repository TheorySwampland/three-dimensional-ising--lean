module

public import UniqueCFT.Conformal.LowOrder
public import UniqueCFT.Conformal.WardOrder

/-! A single open time chamber in each higher even degree is enough.
Permutation symmetry, parity and the two-point law recover all other data. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ}

/-- The time Ward equation in one ordering for each higher even degree. -/
def HigherEvenOrderedTimeWardIdentity (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∀ x : Config 2 n, StrictMono (fun i => x i 0) →
    fderiv ℝ (K n) x (fun i => wardVector (Pi.single 0 1) (x i)) +
      (2 * Δ * ∑ i, x i 0) * K n x = 0

/-- An arbitrary ordering can be recovered by relabelling the real product
tests in the representation of the same moment law. -/
theorem HigherEvenOrderedTimeWardIdentity.higher_even_time_ward
    (h : HigherEvenOrderedTimeWardIdentity Δ K) (hK : RepresentsSeparatedMoments μ K) :
    HigherEvenTimeWardIdentity Δ K :=
  fun n hn he => time_ward_of_ordered hK (h n hn he)

/-- In the critical model all other time identities follow from this one chamber. -/
theorem HigherEvenOrderedTimeWardIdentity.time_ward_identity
    (h : HigherEvenOrderedTimeWardIdentity Δ K)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) : TimeWardIdentity Δ K :=
  time_ward_of_higher_even hμ hK (similarity_covariant hμ hs hK) (h.higher_even_time_ward hK)

/-- A necessary and sufficient condition for a critical, scale-covariant
magnetization limit to have conformally covariant separated correlations. -/
theorem conformal_iff_higher_even_ordered_time_ward
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K ↔ HigherEvenOrderedTimeWardIdentity Δ K := by
  rw [conformal_iff_higher_even_time_ward hμ hs hK]
  exact ⟨fun h n hn he x hx => h n hn he x hx.injective, fun h => h.higher_even_time_ward hK⟩

end UniqueCFT
end
