module

public import UniqueCFT.Analysis.Rigidity.Profile.Configuration

/-! Mark operations on the integer grid commute exactly with
taking a real position or a mesh cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι : Type*}

def placeGrid (x : Grid (ι × Fin 3)) (i : ι) : Grid (Fin 3) := fun k => x (i,k)

def extendGrid (x : Grid (ι × Fin 3)) (z : Grid (Fin 3)) : Grid (Option ι × Fin 3) :=
  fun j => match j.1 with
    | none => z j.2
    | some i => x (i,j.2)

def dropGrid (y : Grid (Option ι × Fin 3)) : Grid (ι × Fin 3) := fun j => y (some j.1,j.2)

theorem placeGrid_none (x : Grid (ι × Fin 3)) (z : Grid (Fin 3)) :
    placeGrid (extendGrid x z) none = z := rfl

theorem placeGrid_some (x : Grid (ι × Fin 3)) (z : Grid (Fin 3)) (i : ι) :
    placeGrid (extendGrid x z) (some i) = placeGrid x i := rfl

theorem dropGrid_extendGrid (x : Grid (ι × Fin 3)) (z : Grid (Fin 3)) :
    dropGrid (extendGrid x z) = x := rfl

theorem extendGrid_dropGrid (y : Grid (Option ι × Fin 3)) :
    extendGrid (dropGrid y) (placeGrid y none) = y := by
  funext j
  rcases j with ⟨_|i,k⟩ <;> rfl

theorem site_placeGrid (b n : ℕ) (x : Grid (ι × Fin 3)) (i : ι) :
    site b n (placeGrid x i) = place (site b n x) i := rfl

theorem site_dropGrid (b n : ℕ) (y : Grid (Option ι × Fin 3)) :
    site b n (dropGrid y) = drop (site b n y) := rfl

theorem site_extendGrid (b n : ℕ) (x : Grid (ι × Fin 3)) (z : Grid (Fin 3)) :
    site b n (extendGrid x z) = extend (site b n x) (site b n z) := by
  funext j
  rcases j with ⟨_|i,k⟩ <;> rfl

theorem realPoint_placeGrid (x : Grid (ι × Fin 3)) (i : ι) :
    realPoint (placeGrid x i) = place (realPoint x) i := rfl

theorem realPoint_dropGrid (y : Grid (Option ι × Fin 3)) :
    realPoint (dropGrid y) = drop (realPoint y) := rfl

theorem realPoint_extendGrid (x : Grid (ι × Fin 3)) (z : Grid (Fin 3)) :
    realPoint (extendGrid x z) = extend (realPoint x) (realPoint z) := by
  funext j
  rcases j with ⟨_|i,k⟩ <;> rfl

theorem cell_place (b n : ℕ) (x : Config ι) (i : ι) :
    cell b n (place x i) = placeGrid (cell b n x) i := rfl

theorem cell_drop (b n : ℕ) (y : Config (Option ι)) :
    cell b n (drop y) = dropGrid (cell b n y) := rfl

theorem cell_extend (b n : ℕ) (x : Config ι) (z : Vector) :
    cell b n (extend x z) = extendGrid (cell b n x) (cell b n z) := by
  funext j
  rcases j with ⟨_|i,k⟩ <;> rfl

end UniqueCFT.Rigidity.Profile
end
