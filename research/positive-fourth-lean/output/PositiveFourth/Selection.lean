module

public import NonGaussianQFT.Power
import NonGaussianQFT.Growth

/-! Keep the bubble estimate when extracting the common OS tangent. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open NonzeroQFT

/-- The constant is chosen before any smearing. We only ask for this bound
on the radii used in the convergence theorem. -/
structure BubbleScales (ν : CriticalState) (N : ℕ → ℕ) : Prop where
  two_le : ∀ j, 2 ≤ N j
  bound : ∃ C : ℝ, 0 < C ∧ ∀ j,
    (∑ x ∈ box (N j), spinCorrelation ν x ^ 2) ≤
      C * boxSusceptibility ν (N j) ^ 2 / (N j : ℝ)^3

/-- Retain the estimate used in B, including after the compactness extraction.
The same radii give the OS law, the separated witness and the bubble bound. -/
theorem CriticalState.exists_fourthTangent_with_bubble (ν : CriticalState) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), FourthTangent ν N μ ∧ BubbleScales ν N := by
  obtain ⟨δ, hδ, hδ', hrec⟩ := ν.hasSupervolumeSusceptibility
  obtain ⟨B, _, hB⟩ := exists_boxSusceptibility_quadratic_upper ν
  obtain ⟨N, hN, hr⟩ := exists_balanced_susceptibility_record (boxSusceptibility ν)
    (fun n _ => ν.boxSusceptibility_pos n) ⟨B, hB⟩ δ hδ hδ' hrec
  obtain ⟨C, hC, hbound⟩ := ν.exists_bubble_bound_of_record hδ
  have hb (j) := hbound (N j) (hr j).1.two_le (hr j).2
  obtain ⟨d, hd, hdef⟩ := ν.hasFourthCumulantBound.exists_probe_deficit hC
  obtain ⟨k, μ, _, hμ⟩ := ν.exists_fourthTangent_of_deficit N hN (fun j => (hr j).1) hd
    (fun j => hdef _ (hr j).1.two_le (hb j))
  exact ⟨N ∘ k, μ, hμ, fun j => (hr (k j)).1.two_le, C, hC, fun j => hb (k j)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
