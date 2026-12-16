module

public import UniqueCFT.Lattice.Mirror.Action
public import IsingI.BoxHit.Definition

/-! Boundary tests of a single reflected nearest-layer spin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid RandomCurrent.Graph
open IsingI.BoxHit Filter

/-- An observable supported on the lattice boundary at radius `t`. -/
def OnShell {N : ℕ} (t : ℕ) (H : (↥(box N) → Bool) → ℝ) : Prop :=
  ∀ σ τ, (∀ y : ↥(box N), t = latticeRadius y.val → σ y = τ y) → H σ = H τ

/-- A uniform bound for boundary records at a fixed scale, after taking
the free outer volume sufficiently large. Normalization cancels between
the two unnormalized spin averages. -/
def SingleBoundary (ν : CriticalState) (C : ℝ) (t : ℕ) : Prop :=
  ∀ i : Fin 3, ∀ᶠ N : ℕ in atTop, ∀ x : ↥(box N), x.val = Pi.single i 1 →
    ∀ H : (↥(box N) → Bool) → ℝ, OnShell t H →
    |spinAvg (fun σ => weight (graph (box N)) Finset.univ σ *
      ((DSS.sgn (σ x) - DSS.sgn (σ ((foldedBox N i).flip x))) * H σ))| ≤
      C * Real.sqrt (density ν t) / (t : ℝ) *
        spinAvg (fun σ => weight (graph (box N)) Finset.univ σ * |H σ|)

end UniqueCFT.Mirror
end
