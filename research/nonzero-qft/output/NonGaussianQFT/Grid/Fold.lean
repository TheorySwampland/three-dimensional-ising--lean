module

public import NonGaussianQFT.Grid.FoldAction
public import NonGaussianQFT.Fold.Glue

/-! The critical free box folded across any coordinate plane through the origin. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open RandomCurrent

/-- The two copies of the half-box use the same vertex and bond labels.
The plane is included in both, with half its coupling in each copy. -/
def foldedBox (r : ℕ) (i : Fin 3) : FoldedGraph ↥(box r) ↥(bonds (box r)) :=
  FoldedGraph.ofAction (graph (box r)) (BoxFold.half r i)
    (BoxFold.side r i) (BoxFold.plane r i) (BoxFold.flip r i)
    BoxFold.invol BoxFold.fixed (BoxFold.disjoint r i) BoxFold.opposite
    BoxFold.cover BoxFold.inner BoxFold.join

@[simp] theorem foldedBox_full (r : ℕ) (i : Fin 3) :
    (foldedBox r i).full = graph (box r) := rfl

variable {r : ℕ} {i : Fin 3}

@[simp] theorem foldedBox_mem_side {x : ↥(box r)} :
    x ∈ (foldedBox r i).side ↔ 0 < x.val i := BoxFold.mem_side

@[simp] theorem foldedBox_mem_plane {x : ↥(box r)} :
    x ∈ (foldedBox r i).plane ↔ x.val i = 0 := BoxFold.mem_plane

@[simp] theorem foldedBox_mem_front {x : ↥(box r)} :
    x ∈ (foldedBox r i).front ↔ 0 ≤ x.val i := by
  rw [FoldedGraph.front, Finset.mem_union, foldedBox_mem_side, foldedBox_mem_plane]
  omega

@[simp] theorem foldedBox_flip_val (x : ↥(box r)) :
    ((foldedBox r i).flip x).val = reflectSite i x.val := rfl

@[simp] theorem foldedBox_pairValue (x y : ↥(box r)) :
    (foldedBox r i).pairValue x y = G (box r) x.val y.val :=
  (G_of_mem x.property y.property).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
