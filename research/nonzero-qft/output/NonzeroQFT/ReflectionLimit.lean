module

public import NonzeroQFT.MirrorLimit
public import NonzeroQFT.ReflectionSplit

/-! The free-boundary thermodynamic limit preserves spin reflection positivity. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped BigOperators Topology

/-- The positive-time reflection inequality for the finite free Gibbs expectation. -/
def FreeBoxSpinReflectionPositive (β : ℝ) : Prop :=
  ∀ (r : ℕ) (A : BoxConfig r → ℂ),
    (∀ σ τ, (∀ z : ↥(box r), 0 < z.val 0 → σ z = τ z) → A σ = A τ) →
    let q := (∑ σ : BoxConfig r,
      starRingEnd ℂ (A (σ ∘ reflectionBoxSite r)) * A σ * (weight β .free σ : ℂ)) /
        ∑ σ : BoxConfig r, (weight β .free σ : ℂ)
    q.im = 0 ∧ 0 ≤ q.re

/-- The finite free Gibbs inequalities pass to the continuous positive-time spin
observables in the thermodynamic limit. -/
theorem IsFreeBoundaryState.latticeSpinReflectionPositive {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    (hfinite : FreeBoxSpinReflectionPositive β) :
    LatticeSpinReflectionPositive ν :=
  hν.mirrorSpinReflectionPositive_of_box timeMirror hfinite

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
