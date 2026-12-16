module

public import UniqueCFT.Lattice.Mirror.Connection
import UniqueCFT.Lattice.Cluster.MonotoneEndpoint

/-! A union bound over families of terminal sets in the folded graph.
Patches may overlap. No independence between their crossings is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {U U' W W' : Finset V}

namespace Mixing

open scoped Classical

/-- A family covering all terminal pairs suffices. The two coordinates of
the cover need not be chosen independently. -/
theorem fkConnection_le_cover (g : Graph V E) (D : Finset V) (P : Finset ι)
    (X Y : ι → Finset V)
    (hc : ∀ x ∈ U, ∀ y ∈ W, ∃ j ∈ P, x ∈ X j ∧ y ∈ Y j) :
    fkConnection g D U W ≤ ∑ j ∈ P, fkConnection g D (X j) (Y j) := by
  simp only [fkConnection, div_eq_mul_inv, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (g.Z_pos D).le)
  rw [Finset.sum_comm (s := P)]
  refine Finset.sum_le_sum fun B _ => ?_
  let F (j : ι) := if fkConnects g (X j) (Y j) B then fkMass g D B else 0
  have hn (j : ι) (_ : j ∈ P) : 0 ≤ F j := by
    unfold F
    split
    · exact fkMass_nonneg g D B
    · exact le_rfl
  change _ ≤ ∑ j ∈ P, F j
  split
  · next h =>
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    obtain ⟨j, hj, hx', hy'⟩ := hc x hx y hy
    have he : fkConnects g (X j) (Y j) B := ⟨x, hx', y, hy', hxy⟩
    exact (show fkMass g D B = F j from (ite_eq_left he).symm).le.trans
      (Finset.single_le_sum hn hj)
  · exact Finset.sum_nonneg hn

end Mixing

namespace Mirror

open Mixing

variable (M : FoldedGraph V E)

theorem disagree_mono (hu : U ⊆ U') (hw : W ⊆ W') :
    disagree M U W ≤ disagree M U' W' :=
  sectorAvg_mono M (fun _ _ => fkConnection_endpoints _ _ hu hw)

theorem sectorAvg_sum (P : Finset ι) (F : ι → Finset V → ℝ) :
    sectorAvg M (fun S => ∑ j ∈ P, F j S) = ∑ j ∈ P, sectorAvg M (F j) := by
  simp only [sectorAvg, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem disagree_le_cover (P : Finset ι) (X Y : ι → Finset V)
    (hc : ∀ x ∈ U, ∀ y ∈ W, ∃ j ∈ P, x ∈ X j ∧ y ∈ Y j) :
    disagree M U W ≤ ∑ j ∈ P, disagree M (X j) (Y j) := by
  unfold disagree
  rw [← sectorAvg_sum M P (fun j => disagreeAt M (X j) (Y j))]
  exact sectorAvg_mono M fun _ _ => fkConnection_le_cover _ _ P X Y hc

end Mirror
end UniqueCFT
end
