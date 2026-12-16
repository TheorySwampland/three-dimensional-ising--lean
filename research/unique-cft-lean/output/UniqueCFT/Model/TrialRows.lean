module

public import UniqueCFT.Model.CompletedRows
public import UniqueCFT.Model.FiniteArm.Result
public import UniqueCFT.Model.BalancedRows

/-! The variation of marked words on a physical reconstruction is
available at every radius. For a balanced tangent this also realizes
the common trial rows for the two endpoint arguments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

theorem physical_stages (ν : CriticalState) (p : NormalizationTest) :
    Selection.FiniteArm.PhysicalStages ν p := by
  intro mesh μ R hμ hR
  dsimp only
  intro hc ht
  filter_upwards with r
  exact GNS.completed_stage_rows hμ hR hc ht r

theorem BalancedTangent.trial_rows {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {R : WightmanFamily 2} {t : ℕ → ℝ} {α x y : ℝ}
    (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2) : GNS.TrialRows h.field hR :=
  h.trial_rows_of_stages hR hα ha ((physical_stages ν p) _ μ R h.field hR
    (h.isolated_cost hR hα ha) (h.thin_control hR hα ha).range)

end UniqueCFT
end
