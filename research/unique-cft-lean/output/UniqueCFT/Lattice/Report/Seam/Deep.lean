module

public import UniqueCFT.Lattice.Report.Seam.Safety
import IsingI.Harnack.Cut

/-! Conditioning on every wall cell screens all deep spins from the
remaining cells and any additional exterior record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Seam

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open UniqueCFT.Transfer (Boundary)

variable {D : ℕ}

theorem deep_boundary (hD : 0 < D) (J : Finset Site) :
    Boundary (↑((deep J).biUnion (cell D))) ((wall J).biUnion (cell D)) := by
  intro n i hi j hj
  right
  by_cases hh : latticeRadius (j.val - i.val) ≤ 1
  · obtain ⟨z,hz,hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨w,hw⟩ := exists_cell hD j.val
    rcases deep_or_wall hz (adjacent_cells hi hw hh) with h | h
    · exact False.elim (hj (Finset.mem_biUnion.mpr ⟨w,h,hw⟩))
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨w,h,hw⟩)
  · exact Or.inr (IsingI.Harnack.cut i.val 1 i j
      (by rw [sub_self, latticeRadius_eq_zero.mpr rfl]; decide) (lt_of_not_ge hh))

theorem separates_deep (ν : CriticalState) (hD : 0 < D) (J C : Finset Site)
    (hC : ∀ x ∈ C, x ∉ J.biUnion (cell D)) :
    Entropy.Transfer.Separates ν.val ((deep J).biUnion (cell D))
      ((wall J).biUnion (cell D)) (((J \ deep J) \ wall J).biUnion (cell D) ∪ C) := by
  apply (deep_boundary hD J).separates ν (fun _ hx => hx)
  intro x hx h
  obtain ⟨z,hz,hcell⟩ := Finset.mem_biUnion.mp h
  rcases Finset.mem_union.mp hx with h₁ | h₂
  · obtain ⟨w,hw,hw'⟩ := Finset.mem_biUnion.mp h₁
    obtain rfl := cell_unique hcell hw'
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2 hz
  · exact hC x h₂ (Finset.mem_biUnion.mpr ⟨z,(mem_deep.mp hz).1,hcell⟩)

end UniqueCFT.Report.Seam
end
