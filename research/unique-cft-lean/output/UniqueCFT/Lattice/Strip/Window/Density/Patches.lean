module

public import UniqueCFT.Lattice.Strip.Window.Density.Chart
public import UniqueCFT.Lattice.Strip.Window.PhysicalPatch

/-! Two disjoint buffered cores on the actual neutral-frame mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Buffer

variable {a : ℕ → ℝ} (ha : IsVanishingMesh a) (u v : Planar.Patch)
    (hd : Disjoint (closure u.window) (closure v.window))

include hd in
theorem disjoint_windows (n : ℕ) :
    Disjoint (u.windowSites ha n) (v.windowSites ha n) :=
  Finset.disjoint_left.mpr fun i hi hj => Set.disjoint_left.mp hd
    (subset_closure ((u.mem_windowSites ha n i).mp hi))
    (subset_closure ((v.mem_windowSites ha n i).mp hj))

def pair (n : ℕ) : Pair where
  first := u.coreSites ha n
  second := v.coreSites ha n
  disjoint := (disjoint_windows ha u v hd n).mono
    (u.coreSites_subset ha n) (v.coreSites_subset ha n)

variable (V : ℕ → Finset PlaneSite)
    (hv : ∀ n, u.windowSites ha n ∪ v.windowSites ha n ⊆ V n)

def patches (n : ℕ) : Buffer (pair ha u v hd n) where
  volume := V n
  first := u.ringSites ha n
  second := v.ringSites ha n
  contain := (Finset.union_subset_union (u.coreSites_subset ha n)
    (v.coreSites_subset ha n)).trans (hv n)
  separate := (disjoint_windows ha u v hd n).mono Finset.sdiff_subset Finset.sdiff_subset
  outside := by
    have h := disjoint_windows ha u v hd n
    have hc := u.coreSites_subset ha n
    have hd' := v.coreSites_subset ha n
    have hx := hv n
    change u.windowSites ha n \ u.coreSites ha n ∪ (v.windowSites ha n \ v.coreSites ha n)
      ⊆ V n \ (u.coreSites ha n ∪ v.coreSites ha n)
    intro i hi
    grind [Finset.disjoint_left]

theorem patches_left (n : ℕ) : (patches ha u v hd V hv n).left = u.windowSites ha n :=
  Finset.union_sdiff_of_subset (u.coreSites_subset ha n)

theorem patches_right (n : ℕ) : (patches ha u v hd V hv n).right = v.windowSites ha n :=
  Finset.union_sdiff_of_subset (v.coreSites_subset ha n)

theorem patches_rest (n : ℕ) :
    (patches ha u v hd V hv n).rest = V n \ (u.windowSites ha n ∪ v.windowSites ha n) := by
  have h₁ := patches_left ha u v hd V hv n
  have h₂ := patches_right ha u v hd V hv n
  rw [← h₁, ← h₂, rest, left, right]
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_union]
  change (_ ∧ _) ↔ ((i ∈ (patches ha u v hd V hv n).volume) ∧ _)
  tauto

end Buffer


end UniqueCFT.StripWindow
end
