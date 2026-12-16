module

public import UniqueCFT.Conformal.LowOrderOrdered
public import UniqueCFT.Conformal.WardPatch

/-! Only a neighborhood of the unit time point in each higher even order
needs to be checked. The neighborhood may shrink with the number of insertions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ}

/-- Local equations on strictly time-ordered tuples in even degrees at least four. -/
def HigherEvenPatchWard (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ U ∈ 𝓝 (Pi.single 0 1 : Point 2),
    ∀ x : Config 2 n, StrictMono (fun i => x i 0) →
      (∀ i, x i ∈ U) → timeWardResidual Δ K x = 0

/-- Shrinking a fixed finite configuration into a patch preserves its Ward equation. -/
theorem HigherEvenPatchWard.ordered (h : HigherEvenPatchWard Δ K)
    (hK : RepresentsSeparatedMoments μ K) (hsim : SimilarityCovariant Δ K) :
    HigherEvenOrderedTimeWardIdentity Δ K := by
  intro n hn he x hx
  obtain ⟨U, hU, hw⟩ := h n hn he
  obtain ⟨_, _, hk⟩ := hK
  exact time_ward_of_patch (hk n).1 hsim hU hw x hx

/-- The positive-time region is one admissible patch in every arity. -/
theorem higher_even_patch_ward_of_positive
    (hw : ∀ n : ℕ, 4 ≤ n → Even n → ∀ x : Config 2 n, StrictMono (fun i => x i 0) →
      (∀ i, 0 < x i 0) → timeWardResidual Δ K x = 0) : HigherEvenPatchWard Δ K := by
  have hU : {y : Point 2 | 0 < y 0} ∈ 𝓝 (Pi.single 0 1 : Point 2) :=
    (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simp)
  exact fun n hn he => ⟨_, hU, hw n hn he⟩

/-- On any scale-covariant critical Ising limit the local time equations in
these arities are equivalent to conformal covariance at every separated tuple. -/
theorem conformal_iff_higher_even_patch_ward
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K ↔ HigherEvenPatchWard Δ K := by
  rw [conformal_iff_higher_even_ordered_time_ward hμ hs hK]
  exact ⟨fun h => higher_even_patch_ward_of_positive (fun n hn he x hx _ => h n hn he x hx),
    fun h => h.ordered hK (similarity_covariant hμ hs hK)⟩

end UniqueCFT
end
