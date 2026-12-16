module

public import UniqueCFT.Observation.TilingNeighborhood

/-! An ordinary cell induces an involution of the full finite grid.
It acts by physical mirror reflection on the local neighborhood and
fixes the rest of the grid, including every frozen boundary cell. -/

@[expose] public section
namespace UniqueCFT.Observation.Tiling

variable {N M K : ℕ} {p q : Position} {z w : Index}

/-- Reflect cell centers across the plane through z normal to axis a. -/
def mirrorIndex (a : Fin 3) (z w : Index) : Index :=
  fun i => if i = a then 2 * z i - w i else w i

@[simp] theorem mirrorIndex_self (a : Fin 3) (z : Index) : mirrorIndex a z z = z := by
  funext i
  unfold mirrorIndex
  split <;> omega

@[simp] theorem mirrorIndex_twice (a : Fin 3) (z w : Index) :
    mirrorIndex a z (mirrorIndex a z w) = w := by
  funext i
  unfold mirrorIndex
  split <;> omega

theorem Near.mirror (h : Near z M w) (a : Fin 3) : Near z M (mirrorIndex a z w) := by
  intro i
  have := h i
  unfold mirrorIndex
  split <;> omega

/-- The part of the grid on which a local observation can depend. -/
def InPatch (p : Position) (M : ℕ) (q : Position) : Prop :=
  q.1 = p.1 ∧ Near p.2 M q.2

instance (p : Position) (M : ℕ) (q : Position) : Decidable (InPatch p M q) := by
  unfold InPatch
  infer_instance

theorem InPatch.self (p : Position) (M : ℕ) : InPatch p M p := ⟨rfl, Near.refl _ _⟩

theorem InPatch.not_frozen (h : InPatch p M q) (hp : p.2 ∈ ordinary N M p.1) :
    q ∉ frozen N M K := by
  rcases q with ⟨k, w⟩
  obtain ⟨he, hw⟩ := h
  change k = p.1 at he
  subst k
  exact near_not_frozen hp hw

/-- Extend the reflection by the identity outside the local patch. -/
def patchMirror (a : Fin 3) (M : ℕ) (p q : Position) : Position :=
  if InPatch p M q then (p.1, mirrorIndex a p.2 q.2) else q

@[simp] theorem patchMirror_self (a : Fin 3) (M : ℕ) (p : Position) :
    patchMirror a M p p = p := by
  simp [patchMirror, InPatch.self]

theorem patchMirror_twice (a : Fin 3) (M : ℕ) (p q : Position) :
    patchMirror a M p (patchMirror a M p q) = q := by
  by_cases h : InPatch p M q
  · have hm : InPatch p M (p.1, mirrorIndex a p.2 q.2) := ⟨rfl, h.2.mirror a⟩
    rw [patchMirror, patchMirror, ite_eq_left h, ite_eq_left hm]
    exact Prod.ext h.1.symm (mirrorIndex_twice _ _ _)
  · simp [patchMirror, h]

theorem patchMirror_mem_grid (a : Fin 3) (hp : p ∈ grid N K)
    (ho : p.2 ∈ ordinary N M p.1) (hq : q ∈ grid N K) :
    patchMirror a M p q ∈ grid N K := by
  unfold patchMirror
  split
  · rename_i h
    exact mem_grid.mpr ⟨(mem_grid.mp hp).1,
      near_mem_layer ho ((h.2.mirror a).mono (by omega))⟩
  · exact hq

/-- The relabeling to use in the priority average for an ordinary cell. -/
def gridMirror (a : Fin 3) (p : ↥(grid N K)) (ho : p.val.2 ∈ ordinary N M p.val.1) :
    Equiv.Perm ↥(grid N K) where
  toFun q := ⟨patchMirror a M p q, patchMirror_mem_grid a p.property ho q.property⟩
  invFun q := ⟨patchMirror a M p q, patchMirror_mem_grid a p.property ho q.property⟩
  left_inv _ := Subtype.ext (patchMirror_twice _ _ _ _)
  right_inv _ := Subtype.ext (patchMirror_twice _ _ _ _)

variable (a : Fin 3) (c : ↥(grid N K)) (ho : c.val.2 ∈ ordinary N M c.val.1)

@[simp] theorem gridMirror_self : gridMirror a c ho c = c :=
  Subtype.ext (patchMirror_self a M c)

theorem gridMirror_patch (u : ↥(grid N K)) (hu : InPatch c M u) :
    (gridMirror a c ho u).val = (c.val.1, mirrorIndex a c.val.2 u.val.2) :=
  ite_eq_left hu

theorem gridMirror_frozen (u : ↥(grid N K)) (hu : u.val ∈ frozen N M K) :
    gridMirror a c ho u = u :=
  Subtype.ext (ite_eq_right (fun h : InPatch c M u => h.not_frozen ho hu))

end UniqueCFT.Observation.Tiling
