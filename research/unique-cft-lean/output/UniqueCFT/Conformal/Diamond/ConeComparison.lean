module

public import UniqueCFT.Geometry.Cone.Angular.Limit
public import UniqueCFT.Conformal.Diamond.ConeReading

/-! At a completed probe, the finite-diamond readings already satisfy
the interval continuity and monotonicity assumptions. This leaves only
the two angular comparisons at each long interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Cone GNS.Spectrum Set

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R) {L t ρ : ℝ} (hL : 0 ≤ L)

/-- Both directions use the same quadratic deficit and the same
translation coefficient for this vector. -/
def ProbeComparison (ρ : ℝ) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) 1, ∀ A ∈ completed hμ hR (-ρ) (2*ρ),
    let S := lineReading (completedLine hμ hR hL) ((timeHeat R).T t (A (GNS.vacuum R)))
    ∃ (b : ℝ) (q : ℝ → ℝ), (∀ T, 0 ≤ q T) ∧
      (∀ T s : ℝ, L < s → ∃ H, AngularComparison (S T) s (b*s - q (T+s)/s) H) ∧
      (∀ T s : ℝ, L < s → ∃ H, AngularComparison
        (fun u => S (T-u) u) s (b*s - q (T-s)/s) H)

variable {hμ hR hL}

theorem ProbeComparison.completed (h : ProbeComparison hμ hR hL ρ) (hr : 2*ρ ≤ L) :
    CompletedHeights hμ hR hL ρ := by
  intro t ht A hA
  obtain ⟨b,q,hq,hf,hb⟩ := h t ht A hA
  refine ⟨b,q,hL,hq,?_,?_⟩
  · intro T s hs
    obtain ⟨_,he⟩ := hf T s hs
    obtain ⟨hm,hc⟩ := probe_left hμ hR hL hr ht hA T hs
    exact he.hasCap hm hc
  · intro T s hs
    obtain ⟨_,he⟩ := hb T s hs
    obtain ⟨hm,hc⟩ := probe_right hμ hR hL hr ht hA T hs
    exact he.hasCap hm hc

end UniqueCFT.Diamond.Future
end
