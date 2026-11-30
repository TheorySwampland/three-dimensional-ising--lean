module

public import NonzeroQFT.SelectionInput

/-! The elementary affine site mirrors needed for the radial correlation estimate. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Reflect a site lying beyond an integer mirror towards the side containing the
origin. The coordinate mirrors have equation `x i = k`. The diagonal mirrors have
equation `x i - x j = k`. -/
structure SiteMirrorComparison (ν : CriticalState) : Prop where
  coordinate : ∀ (x : Site) (i : Fin 3) (k : ℤ), 0 ≤ k → k ≤ x i →
    spinCorrelation ν x ≤ spinCorrelation ν (Function.update x i (2*k - x i))
  diagonal : ∀ (x : Site) (i j : Fin 3), i ≠ j → ∀ k : ℤ, 0 ≤ k → k ≤ x i - x j →
    spinCorrelation ν x ≤
      spinCorrelation ν (Function.update (Function.update x i (x j + k)) j (x i - k))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
