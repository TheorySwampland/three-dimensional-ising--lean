module

public import UniqueCFT.Lattice.Mirror.Cover.Single
import UniqueCFT.Lattice.Mirror.Difference

/-! The infinite-volume mirror difference and the finite patch comparison
give a uniform crossing estimate on all sufficiently large free volumes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit Filter

variable (ν : CriticalState) {M : ℕ} {C : ℝ}

/-- Disagreement crossing estimate between concentric shells. -/
theorem exists_disagree_shell (hC : 0 < C) (hb : PatchBound ν M C) :
    ∃ D : ℝ, 0 < D ∧ ∀ r R : ℕ, 0 < r → 2 * r ≤ R → ∀ i : Fin 3,
      ∀ᶠ N : ℕ in atTop, disagree (foldedBox N i) (upperShell N i r) (upperShell N i R) ≤
        D * ((r : ℝ) / R) * Real.sqrt (density ν R / density ν r) := by
  obtain ⟨D, hD, hd⟩ := exists_mirror_difference ν
  exact Cover.exists_disagree_shell_of_estimate hC hb hD hd

/-- Single-site disagreement crossing from the first layer. -/
theorem exists_disagree_single (hC : 0 < C) (hb : PatchBound ν M C) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℕ, 2 ≤ R → ∀ i : Fin 3,
      ∀ᶠ N : ℕ in atTop, ∀ x : ↥(box N), x.val = Pi.single i 1 →
        disagree (foldedBox N i) {x} (upperShell N i R) ≤
          D * Real.sqrt (density ν R) / (R : ℝ) := by
  obtain ⟨D, hD, hd⟩ := exists_mirror_difference ν
  exact Cover.exists_disagree_single_of_estimate hC hb hD hd

end UniqueCFT.Mirror
end
