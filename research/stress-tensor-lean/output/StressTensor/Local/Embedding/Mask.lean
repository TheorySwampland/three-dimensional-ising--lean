module

public import StressTensor.Affine.Readout
public import StressTensor.Affine.Rotated.Axis
public import StressTensor.Affine.Rotated.Stable
import UniqueCFT.Lattice.Fusion.Leg.Regular

/-! Exact relabelling of the physical partition in a fixed integer box.
All predecessor sets of all priority orders use the same finite label type. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Embedding

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response.Block (owner owner_shift)
open UniqueCFT.Observation (averageIncrement averageIncrement_relabel cellIncrement)
open StressTensor.Affine.Rotated (Labels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)

variable {s M : ℕ}

def mask (M : ℕ) (S : Finset (Labels M)) (s : ℕ) : Finset Site :=
  S.biUnion fun j => Affine.Rotated.cell 1 0 s M M j.val

theorem mask_stable (M : ℕ) (S : Finset (Labels M)) : Grid.Stable (mask M S) :=
  Affine.Rotated.stable_union (by simp) 0 M S

theorem mem_mask (hs : 0 < s) (S : Finset (Labels M)) (i : Site) :
    i ∈ mask M S s ↔ i ∈ Grid.Box s M ∧ owner s i ∈ S.image Subtype.val := by
  simp only [mask, Finset.mem_biUnion, Affine.Rotated.cell_axis hs le_rfl, Finset.mem_image]
  exact ⟨fun ⟨j,hj,hi,he⟩ => ⟨hi,j,hj,he.symm⟩,
    fun ⟨hi,j,hj,he⟩ => ⟨j,hj,hi,he.symm⟩⟩

theorem mask_eq (hs : 0 < s) (S : Finset (Labels M)) :
    mask M S s = (Grid.Box s M).filter fun i => owner s (i - 0) ∈ S.image Subtype.val := by
  ext i
  rw [mem_mask hs, Finset.mem_filter, sub_zero]

theorem centers_eq (hs : 0 < s) (M : ℕ) : Affine.centers (Grid.Box s M) s 0 = box M := by
  have hzero : (0 : Site) ∈ Grid.Box s M := by
    simp [Grid.Box, Affine.domain, box, Fintype.mem_piFinset]
  ext j
  rw [Affine.mem_centers hs hzero]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [sub_zero, ← Affine.Rotated.owner_axis hs]
    apply Affine.Rotated.owner_in_box
    rw [Affine.Rotated.coord, Matrix.transpose_one, Matrix.one_mulVec, sub_zero]
    exact (Grid.mem_box hs M i).mp hi
  intro hj
  refine ⟨s • j,?_,?_⟩
  · have he : latticePoint (Grid.mesh s) (s • j) = latticePoint 1 j := by
      funext i
      rw [Grid.mesh_eq s hs, latticePoint, latticePoint, Pi.smul_apply, nsmul_eq_mul]
      push_cast
      rw [inv_mul_cancel_left₀ (by positivity : (s:ℝ) ≠ 0), one_mul]
    rw [Grid.mem_box hs, he, UniqueCFT.Fusion.scaled_norm one_pos, one_mul]
    exact_mod_cast mem_box_iff_latticeRadius_le.mp hj
  · rw [sub_zero, ← zero_add (s • j), owner_shift hs, Affine.owner_zero hs, zero_add]

def labels (hs : 0 < s) (M : ℕ) : Affine.Label (Grid.Box s M) s 0 ≃ Labels M :=
  Equiv.subtypeEquiv (Equiv.refl Site) (fun i => by
    change i ∈ Affine.centers (Grid.Box s M) s 0 ↔ i ∈ box M
    rw [centers_eq hs])

@[simp] theorem labels_val (hs : 0 < s) (j : Affine.Label (Grid.Box s M) s 0) :
    (labels hs M j).val = j.val := rfl

theorem labels_origin (hs : 0 < s) (M : ℕ) :
    labels hs M (Affine.origin (Grid.Box s M) s 0) = Affine.Rotated.origin M := by
  exact Subtype.ext rfl

def active (M : ℕ) (S : Finset (Labels M)) (s : ℕ) : Finset ↥(Grid.Box s M) :=
  Finset.univ.filter fun i => i.val ∈ mask M S s

theorem visible_eq (hs : 0 < s) (S : Finset (Affine.Label (Grid.Box s M) s 0)) :
    Affine.visible (Grid.Box s M) (Affine.label (Grid.Box s M) s 0) S =
      active M (S.map (labels hs M).toEmbedding) s := by
  ext i
  simp only [Affine.visible, active, Finset.mem_filter, Finset.mem_univ, true_and, mem_mask hs,
    i.property, Finset.mem_image]
  constructor
  · intro hi
    exact ⟨_,Finset.mem_map.mpr ⟨_,hi,rfl⟩,by simp [Affine.label]⟩
  rintro ⟨j,hj,he⟩
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hj
  have he' : u = Affine.label (Grid.Box s M) s 0 i := by
    apply Subtype.ext
    change u.val = owner s (i.val - 0)
    rw [sub_zero]
    exact he
  exact he' ▸ hu

def score (ν : CriticalState) (A : Tensor) (M : ℕ) (s : ℕ) (S : Finset (Labels M)) :=
  Affine.meanScore ν (Grid.Box s M) (Affine.strength ν s) (Affine.velocity A 0) 0 (active M S s)

theorem uncentered_eq (ν : CriticalState) (A : Tensor) (hs : 0 < s) (M : ℕ) :
    Affine.uncentered ν (Grid.Box s M) (Affine.strength ν s) (Affine.velocity A 0) 0
      (Affine.label (Grid.Box s M) s 0) (Affine.origin (Grid.Box s M) s 0) =
      averageIncrement (score ν A M s) (Affine.Rotated.origin M) := by
  rw [← labels_origin hs M]
  refine averageIncrement_relabel (labels hs M) _ _ _ (fun S _ => ?_)
  simp only [cellIncrement, score, visible_eq hs, Finset.map_insert]
  rfl

end StressTensor.Local.Embedding
end
