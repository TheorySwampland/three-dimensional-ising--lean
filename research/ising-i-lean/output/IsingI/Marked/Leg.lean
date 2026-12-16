module

public import IsingI.Marked.Definition
public import IsingI.WireBound.Basic

/-! Interface between wiring the two reflected windows and the
pointwise double-leg estimate on arbitrary lattice domains. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Grid

/-- Any upper bound on the finite-strength two-wire correlation of T
also bounds a folded hit in a symmetric subdomain. -/
def FoldHitComparison (g : ℝ → WireBound.Pairing) : Prop :=
  ∀ (n : ℕ) (i : Fin 3) {H W : Finset ↥(box n)}, H ⊆ (foldedBox n i).side →
    W ⊆ (foldedBox n i).side → ∀ (o : Site) (r : ℕ), W = window n o r →
    ∀ {T : Finset Site}, (∀ z ∈ (foldedBox n i).both H H, z.val ∈ T) →
      translate o (box r) ⊆ T → translate (reflectSite i o) (box r) ⊆ T →
      translate o (box r) ⊆ box n → ∀ {C : ℝ},
        (∀ t : ℝ, 0 ≤ t → g t T o (reflectSite i o) r ≤ C) →
          foldHit (foldedBox n i) H W ≤ C

end IsingI.BoxHit
end
