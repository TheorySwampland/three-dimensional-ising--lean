module

public import NonGaussianQFT.Grid.Basic
public import NonzeroQFT.MirrorGeometry

/-! Coordinate folding on a cubic box. The lattice labels record only the
positive orientation of each bond. Reflection interchanges its endpoints
precisely when its direction is normal to the plane. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.BoxFold

open RandomCurrent

/-- Strictly positive sites, excluding the fixed plane. -/
def side (r : ℕ) (i : Fin 3) : Finset ↥(box r) :=
  Finset.univ.filter fun x => 0 < x.val i

/-- Sites common to the two closed half-boxes. -/
def plane (r : ℕ) (i : Fin 3) : Finset ↥(box r) :=
  Finset.univ.filter fun x => x.val i = 0

/-- Coordinate reflection restricted to the box. -/
def flip (r : ℕ) (i : Fin 3) : Equiv.Perm ↥(box r) := (coordinateMirror i).boxSite r

variable {r : ℕ} {i : Fin 3}

@[simp] theorem mem_side {x : ↥(box r)} : x ∈ side r i ↔ 0 < x.val i := by
  simp [side]

@[simp] theorem mem_plane {x : ↥(box r)} : x ∈ plane r i ↔ x.val i = 0 := by
  simp [plane]

theorem flip_val (x : ↥(box r)) : (flip r i x).val = reflectSite i x.val := rfl

@[simp] theorem flip_height (x : ↥(box r)) : (flip r i x).val i = -x.val i :=
  (coordinateMirror i).height_site x.val

@[simp] theorem invol (x : ↥(box r)) : flip r i (flip r i x) = x :=
  (coordinateMirror i).boxSite_apply_apply r x

theorem fixed (x : ↥(box r)) (hx : x ∈ plane r i) : flip r i x = x :=
  Subtype.ext ((coordinateMirror i).fixed x.val (mem_plane.mp hx))

theorem disjoint (r : ℕ) (i : Fin 3) : Disjoint (side r i) (plane r i) :=
  Finset.disjoint_left.mpr fun _ hx hy => (mem_side.mp hx).ne' (mem_plane.mp hy)

theorem opposite (x : ↥(box r)) (hx : x ∈ side r i) : flip r i x ∉ side r i := by
  simp only [mem_side, flip_height] at hx ⊢
  omega

theorem cover (x : ↥(box r)) :
    x ∈ side r i ∨ x ∈ plane r i ∨ flip r i x ∈ side r i := by
  simp only [mem_side, mem_plane, flip_height]
  omega

theorem mem_flip_map {x : ↥(box r)} {S : Finset ↥(box r)} :
    x ∈ S.map (flip r i).toEmbedding ↔ flip r i x ∈ S := by
  rw [Finset.mem_map_equiv, show (flip r i).symm x = flip r i x from
    (flip r i).symm_apply_eq.mpr (invol x).symm]

/-- In direction `i` the image of the upper endpoint is the new lower endpoint. -/
def reflectBond (i : Fin 3) (e : BoxBond) : BoxBond :=
  (if e.2 = i then reflectSite i (boxBondTarget e) else reflectSite i e.1, e.2)

theorem reflectBond_target (i : Fin 3) (e : BoxBond) :
    boxBondTarget (reflectBond i e) =
      if e.2 = i then reflectSite i e.1 else reflectSite i (boxBondTarget e) := by
  rcases e with ⟨x, j⟩
  by_cases hj : j = i
  · subst j
    funext k
    by_cases hk : k = i <;> simp [reflectBond, boxBondTarget, reflectSite_apply, hk]
  · funext k
    by_cases hk : k = i <;>
      simp [reflectBond, boxBondTarget, reflectSite_apply, hk, hj, Ne.symm hj, Pi.single_apply]

theorem reflectBond_invol (i : Fin 3) : Function.Involutive (reflectBond i) := by
  intro e
  have hinv (x : Site) : reflectSite i (reflectSite i x) = x := (coordinateMirror i).invol x
  refine Prod.ext ?_ rfl
  change (if e.2 = i then reflectSite i (boxBondTarget (reflectBond i e))
    else reflectSite i (reflectBond i e).1) = e.1
  rw [reflectBond_target]
  by_cases h : e.2 = i <;> simp [h, reflectBond, hinv]

theorem reflectBond_mem (i : Fin 3) (r : ℕ) (e : BoxBond) :
    reflectBond i e ∈ bonds (box r) ↔ e ∈ bonds (box r) := by
  rw [mem_bonds, reflectBond_target, mem_bonds]
  by_cases h : e.2 = i <;> simp [h, reflectBond, reflectSite_mem_box_iff, and_comm]

/-- Permute all box edges by reflecting in a coordinate plane. -/
def flipEdge (r : ℕ) (i : Fin 3) : Equiv.Perm ↥(bonds (box r)) :=
  (Function.Involutive.toPerm (reflectBond i) (reflectBond_invol i)).subtypeEquiv
    (fun e => (reflectBond_mem i r e).symm)

/-- The unordered pair of endpoints commutes with reflection. -/
theorem flipEdge_ends (e : ↥(bonds (box r))) :
    let g := graph (box r)
    (g.left (flipEdge r i e) = flip r i (g.left e) ∧
      g.right (flipEdge r i e) = flip r i (g.right e)) ∨
    (g.left (flipEdge r i e) = flip r i (g.right e) ∧
      g.right (flipEdge r i e) = flip r i (g.left e)) := by
  have hv : (flipEdge r i e).val = reflectBond i e.val := rfl
  simp only [Subtype.ext_iff, left_val, right_val, flip_val, hv, reflectBond_target]
  by_cases h : e.val.2 = i <;> simp [h, reflectBond]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.BoxFold
end
