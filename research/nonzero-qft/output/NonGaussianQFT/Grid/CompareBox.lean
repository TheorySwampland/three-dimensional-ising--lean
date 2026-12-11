module

public import NonGaussianQFT.Grid.AttachBasic
public import NonGaussianQFT.Grid.MarkDomain
import NonGaussianQFT.Fold.Compare

/-! Comparison of marked survival and folded attachment in a free lattice
box. Both estimates use the same sum of reflected two-point functions over
the marked sites. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open RandomCurrent

variable {D W : Finset Site}

/-- Sum over an embedded region using the original site labels. -/
theorem sum_inside (hW : W ⊆ D) (F : Site → ℝ) :
    (∑ w ∈ inside D W, F w.val) = ∑ w ∈ W, F w := by
  refine Finset.sum_bij (fun w _ => w.val) (fun _ h => mem_inside.mp h)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  exact fun w hw => ⟨⟨w, hW hw⟩, mem_inside.mpr hw, rfl⟩

theorem disjoint_map_inside (A : Finset ↥D) :
    Disjoint (A.map (Function.Embedding.subtype _)) W ↔ Disjoint A (inside D W) := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h a ha hw
    exact h (Finset.mem_map.mpr ⟨a, ha, rfl⟩) (mem_inside.mp hw)
  · intro h w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
    exact fun hW => h ha (mem_inside.mpr hW)

/-- Use the entire ambient graph as the domain of the marked trial. -/
theorem survival_inside_self (hW : W ⊆ D) (x y : ↥D) :
    (graph D).survival Finset.univ (inside D W) x y = survival D W x.val y.val := by
  simpa only [inside_self] using survival_inside hW (Finset.Subset.refl D) x y

theorem inside_subset_side {i : Fin 3} (r : ℕ) (hw : ∀ w ∈ W, 0 < w i) :
    inside (box r) W ⊆ (foldedBox r i).side :=
  fun _ ha => foldedBox_mem_side.mpr (hw _ (mem_inside.mp ha))

/-- A pinned attached set that avoids all marks is controlled by the
ordinary surviving correlation and the total reflected mass of the marks. -/
theorem attached_avoid_le (r : ℕ) (i : Fin 3) {W : Finset Site} {x : Site}
    (hW : W ⊆ box r) (hw : ∀ w ∈ W, 0 < w i) (hx : x ∈ box r) (hp : 0 < x i) :
    attached r i (fun A => if x ∈ A ∧ Disjoint A W then 1 else 0) ≤
      survival (box r) W x (reflectSite i x) +
        G (box r) x (reflectSite i x) * (2 * ∑ w ∈ W, G (box r) w (reflectSite i w)) := by
  let a : ↥(box r) := ⟨x, hx⟩
  have ha : a ∈ (foldedBox r i).side := foldedBox_mem_side.mpr hp
  have he (A : Finset ↥(box r)) : x ∈ A.map (Function.Embedding.subtype _) ↔ a ∈ A :=
    Finset.mem_map' _ (a := a)
  simpa only [attached, he, disjoint_map_inside, FoldedGraph.pinAvoid, foldedBox_full,
      survival_inside_self hW, foldedBox_pairValue, foldedBox_flip_val,
      sum_inside hW (fun w => G (box r) w (reflectSite i w))] using
    (foldedBox r i).pinAvoid_le (inside_subset_side r hw) ha

/-- Displace an endpoint opposite the marks. The square-root term comes
from reflection positivity on the trials confined to the positive side. -/
theorem survival_move (r : ℕ) (i : Fin 3) {W : Finset Site} {x y z : Site}
    (hW : W ⊆ box r) (hw : ∀ w ∈ W, 0 < w i)
    (hx : x ∈ box r) (hy : y ∈ box r) (hz : z ∈ box r)
    (hxp : 0 < x i) (hyp : 0 < y i) (hzp : 0 < z i) :
    |survival (box r) W x (reflectSite i y) - survival (box r) W x (reflectSite i z)| ≤
      Real.sqrt (G (box r) x (reflectSite i x) * (G (box r) y (reflectSite i y) +
        G (box r) z (reflectSite i z) - 2 * G (box r) y (reflectSite i z))) +
        (G (box r) x (reflectSite i y) + G (box r) x (reflectSite i z)) *
          (2 * ∑ w ∈ W, G (box r) w (reflectSite i w)) := by
  have ha : (⟨x, hx⟩ : ↥(box r)) ∈ (foldedBox r i).side := foldedBox_mem_side.mpr hxp
  have hb : (⟨y, hy⟩ : ↥(box r)) ∈ (foldedBox r i).side := foldedBox_mem_side.mpr hyp
  have hc : (⟨z, hz⟩ : ↥(box r)) ∈ (foldedBox r i).side := foldedBox_mem_side.mpr hzp
  simpa only [foldedBox_full, survival_inside_self hW, foldedBox_pairValue, foldedBox_flip_val,
      sum_inside hW (fun w => G (box r) w (reflectSite i w))] using
    (foldedBox r i).survival_move (inside_subset_side r hw) ha hb hc

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
