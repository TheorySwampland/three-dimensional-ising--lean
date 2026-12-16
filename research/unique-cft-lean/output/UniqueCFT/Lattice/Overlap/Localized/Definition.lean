module

public import UniqueCFT.Lattice.Overlap.Localized.Dose
public import UniqueCFT.Lattice.Overlap.Auxiliary

/-! A window with no dose hypotheses away from a neighborhood of the
sites sampled by the retained positions. The output law is unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory ProbabilityTheory Real QFTInfra.Foundation
open Observation Observation.Gibbs Gaussian
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

/-- Uniform window property for two orthogonal arrays with locally bounded
site weights and finite physical interaction range. The two resolutions
are independent. The measure can be any restriction of volume. -/
def LocalWindows (ν : CriticalState) (γ C L c K δ : ℝ) : Prop :=
  ∀ {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {D I : Finset Site} {v : ↥D → B} {a : ↥I → B}
    {u R T : ℝ} {μ : Measure (Point 2)} [IsFiniteMeasure μ] {r : Point 2 → ↥D},
    0 < u → u ≤ δ → 1 ≤ u * R → 1 ≤ u * T →
    Signal.Orthogonal v → Signal.Orthogonal a →
    (∀ᵐ x ∂μ, SiteDose ν C u R T v a (r x)) →
    InteractionRange v a (u * R) (L * (u * T)) →
    μ ≤ volume → Measurable r →
    (∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹) →
    (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖y - x‖ ≤ L * u) →
    Collision.Window (inputLaw a) (exteriorPrior v) (gridSignal ν R r) γ c K μ u

universe uB

theorem LocalWindows.global {ν : CriticalState} {γ C L c K δ : ℝ}
    (h : LocalWindows.{uB} ν γ C L c K δ) : GridWindows.{uB} ν γ C L c K δ := by
  intro B instB innerB measB borB dimB D I v a u R T μ instμ r
    hu hl hs ht hv ha hv' ha' hvis hm mr hr hdiam
  exact h hu hl hs ht hv ha (.of_forall fun _ => SiteDose.of_global hv' ha' _ _)
    hvis hm mr hr hdiam

end UniqueCFT.Overlap
end
