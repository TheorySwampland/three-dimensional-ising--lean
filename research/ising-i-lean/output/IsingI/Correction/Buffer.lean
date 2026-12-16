module

public import IsingI.Marked.Definition
public import IsingI.WireBound.Basic

/-! A finite-field upper bound on an enclosing ordinary domain controls
the probability of hitting one box in two zero-source currents. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid

/-- A bound uniform in the finite nonnegative wiring field suffices.
The enclosing domain may extend beyond the original observation box. -/
def OrdinaryComparison (m : ℝ → WireBound.Magnetization) : Prop :=
  ∀ (n : ℕ) (D : Finset ↥(box n)) (w : ↥(box n)), w ∈ D →
    ∀ (o : Site) (r : ℕ) (T : Finset Site), box n ⊆ T → translate o (box r) ⊆ T →
      ∀ M : ℝ, 0 ≤ M → (∀ t : ℝ, 0 ≤ t → m t T o r w.val ≤ M) →
        ordinaryHit (graph (box n)) D w (window n o r) ≤ M ^ 2

end IsingI.BoxHit
end
