module

public import NonGaussianQFT.Grid.AttachBasic
public import NonGaussianQFT.Grid.Domain
public import NonGaussianQFT.Fold.Identity

/-! The correlation remaining after removal of the plane-attached sites
equals the difference between the direct and reflected correlations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

variable {r : ℕ} {i : Fin 3} {x y : Site}

private theorem inside_side_sdiff (A : Finset ↥(box r)) :
    inside (box r) ((box r).filter (fun z => 0 < z i) \ A.map (Function.Embedding.subtype _)) =
      (foldedBox r i).side \ A := by
  ext x
  have he : x.val ∈ A.map (Function.Embedding.subtype _) ↔ x ∈ A :=
    Finset.mem_map' _ (a := x)
  simp only [mem_inside, Finset.mem_sdiff, Finset.mem_filter, he, foldedBox_mem_side,
    x.property, true_and]

/-- Average the free two-point function in the positive half-box after
deleting the entire attached set. Deleted endpoints contribute zero. -/
theorem attached_corr (hx : x ∈ box r) (hy : y ∈ box r) (hxpos : 0 < x i) (hypos : 0 < y i) :
    attached r i (fun A => G ((box r).filter (fun z => 0 < z i) \ A) x y) =
      G (box r) x y - G (box r) x (reflectSite i y) := by
  let a : ↥(box r) := ⟨x, hx⟩
  let b : ↥(box r) := ⟨y, hy⟩
  have ha : a ∈ (foldedBox r i).side := foldedBox_mem_side.mpr hxpos
  have hb : b ∈ (foldedBox r i).side := foldedBox_mem_side.mpr hypos
  have he (A : Finset ↥(box r)) :
      (foldedBox r i).full.corrIn ((foldedBox r i).side \ A) a b =
        G ((box r).filter (fun z => 0 < z i) \ A.map (Function.Embedding.subtype _)) x y := by
    rw [foldedBox_full, ← inside_side_sdiff]
    exact corrIn_inside (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) a b
  simpa only [attached, he, foldedBox_pairValue, foldedBox_flip_val] using
    (foldedBox r i).attach_corr ha hb

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
