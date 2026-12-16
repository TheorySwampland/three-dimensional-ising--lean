module

public import UniqueCFT.Lattice.Wiring.Induced
public import UniqueCFT.Lattice.Wiring.Bound
import NonGaussianQFT.Grid.Domain

/-!
# Wired connections on a residual lattice domain

The correlation in the upper bound is evaluated in the same residual
domain as the connection event. It is extended by zero at a deleted
endpoint, so the comparison can be averaged over random deletions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Mixing

theorem domainCorr_eq_G {T : Finset Site} (D : Finset ↥T) (x y : ↥T) :
    (graph T).domainCorr x y D = G (D.image Subtype.val) x.val y.val := by
  change (graph T).corrIn D x y = _
  rw [← corrIn_inside (image_val_subset D), inside_image_val]

theorem exists_fk_patch (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (T : Finset Site) (D : Finset ↥T) (x y : ↥T) (s t : ℕ),
      (0 < s → translate x.val (box (b * s)) ⊆ D.image Subtype.val) →
      (0 < t → translate y.val (box (b * t)) ⊆ D.image Subtype.val) →
      b * s + b * t ≤ latticeRadius (y.val - x.val) →
      ∀ U W : Finset ↥T, U ⊆ D → W ⊆ D →
      (∀ u ∈ U, latticeRadius (u.val - x.val) ≤ s) →
      (∀ w ∈ W, latticeRadius (w.val - y.val) ≤ t) →
      fkWiredConnection (graph T) D U W ≤
        C / (patchScale ν s * patchScale ν t) * (graph T).domainCorr x y D := by
  obtain ⟨b, C, hb, hC, hw⟩ := exists_wired_patch ν
  refine ⟨b, C, hb, hC, ?_⟩
  intro T D x y s t hx hy hxy U W hU hW hu hw'
  rw [fkWiredConnection_eq_induced D U W hU hW, domainCorr_eq_G]
  refine hw _ x.val y.val s t hx hy hxy _ _ ?_ ?_
  · intro i hi
    obtain ⟨u, hmem, he⟩ := mem_patchSites.mp hi
    rw [← he]
    exact hu u hmem
  · intro i hi
    obtain ⟨w, hmem, he⟩ := mem_patchSites.mp hi
    rw [← he]
    exact hw' w hmem

end UniqueCFT.Wiring
end
