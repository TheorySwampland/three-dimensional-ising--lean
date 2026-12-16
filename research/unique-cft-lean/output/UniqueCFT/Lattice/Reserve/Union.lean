module

public import UniqueCFT.Lattice.Reserve.Neighborhood
import UniqueCFT.Entropy.Kosaki.GermUnion

/-! A separated planar union carries precisely its two local records,
up to null sets of any normalized subsequential scaling limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory Bornology QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

theorem lpMeas_localGerm_union_of_separated {ν : CriticalState} {p : NormalizationTest}
    {a : ℕ → ℝ} {μ : FieldLaw} (hμ : IsSubsequentialScalingLimit ν p a μ)
    {U V : Set ℂ} (hU : IsBounded U) (hV : IsBounded V)
    (hsep : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y) :
    lpMeas ℝ ℝ (localGerm (U ∪ V)) 2 μ.toMeasure =
      lpMeas ℝ ℝ (localGerm U ⊔ localGerm V) 2 μ.toMeasure :=
  lpMeas_localGerm_union hU hV (exists_separated_neighborhoods hμ hU hsep)

end UniqueCFT.Coupling

end
