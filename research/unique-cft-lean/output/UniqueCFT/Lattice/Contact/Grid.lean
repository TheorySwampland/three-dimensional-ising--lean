module

public import UniqueCFT.Lattice.Contact.Chart
public import UniqueCFT.Lattice.Wiring.Response

/-! Ordinary lattice domains as windows in the general ambient-graph
interface. A finite set of sites can have arbitrary holes outside the
chosen cube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI Harnack

variable {T : Finset Site} {o : Site} {t s : ℕ} {a : Site → ↥T}

/-- Complete lattice coordinates suffice for all three chart conditions
in a finite induced domain. -/
theorem Intact.of_grid (ha : ∀ y, latticeRadius (y - o) ≤ t → (a y).val = y) :
    Intact (coupling (graph T)) a o t := by
  constructor
  · intro i j hi hj h
    exact ((ha i hi).symm.trans (congrArg Subtype.val h)).trans (ha j hj)
  · intro i j hi hj
    rw [grid_coupling_eq_wall, Wall.J, ha i hi, ha j hj]
  · intro i hi v hv
    have hd : 1 < latticeRadius (v.val - i) := by
      by_contra! h
      apply hv v.val h
      apply Subtype.ext
      apply ha
      have ht := radius_triangle v.val i o
      omega
    exact Harnack.cut i 1 _ _ (by simp [ha i hi.le, latticeRadius]) hd

theorem Outside.of_grid (ha : ∀ y, latticeRadius (y - o) ≤ t → (a y).val = y)
    {x : ↥T} (hx : t < latticeRadius (x.val - o)) : Outside a o t x := by
  intro y hy he
  have hh := ha y hy
  rw [he] at hh
  exact hx.not_ge (hh.symm ▸ hy)

theorem Supported.of_grid (ha : ∀ y, latticeRadius (y - o) ≤ t → (a y).val = y)
    {h : ↥T → ℝ} (hs : Wiring.OnBox o t h) : Supported a o t h := by
  intro i hi
  apply hs
  exact lt_of_not_ge fun h => hi i.val h (Subtype.ext (ha _ h))

/-- The arbitrary value outside the domain will never be read. -/
def gridSite (v : ↥T) (i : Site) : ↥T := if h : i ∈ T then ⟨i, h⟩ else v

theorem gridSite_val (v : ↥T) (hT : translate o (box t) ⊆ T)
    (y : Site) (hy : latticeRadius (y - o) ≤ t) : (gridSite v y).val = y := by
  rw [gridSite, dite_eq_left (hT (mem_cube.mpr hy))]

theorem intact_grid (v : ↥T) (hT : translate o (box t) ⊆ T) :
    Intact (coupling (graph T)) (gridSite v) o t :=
  Intact.of_grid (gridSite_val v hT)

end UniqueCFT.Contact
end
