module

public import StressTensor.Affine.Rotated.Padded
public import StressTensor.Affine.Rotated.Stable
public import StressTensor.Affine.Rotated.Shift
import NonzeroQFT.SelectionMMS

/-! An integral frame realizes every coarse label in the fixed rotated
cube. Relabel the priorities by that fixed set and extend the entire
experiment to the same ambient box as the unrotated observation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTInfra.Foundation QFTModel.Ising3D StressTensor.Local
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius_cast mem_box_iff_latticeRadius_le)

variable {s L M : ℕ} {U : Tensor} {o : Point 2}

def paddedLabel (U : Tensor) (o : Point 2) (s L M : ℕ) (i : ↥(Grid.Box s L)) : Labels M :=
  if h : i.val ∈ domain U o s L M then label U o s L M ⟨i.val,h⟩ else origin M

theorem label_pad (i : ↥(domain U o s L M)) :
    label U o s L M i =
      paddedLabel U o s L M ⟨i.val,domain_subset _ _ _ _ _ i.property⟩ :=
  by rw [paddedLabel, dite_eq_left i.property]

theorem padded_cell_mask (J : Finset (Labels M)) (i : ↥(Grid.Box s L)) :
    i.val ∈ J.biUnion (fun j => cell U o s L M j.val) ↔
      i.val ∈ domain U o s L M ∧ i ∈ visible (Grid.Box s L) (paddedLabel U o s L M) J := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j,hj,hi⟩
    have hv := (mem_cell.mp hi).1
    refine ⟨hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [paddedLabel, dite_eq_left hv, (label_eq ⟨i.val,hv⟩ j).mpr hi]
    exact hj
  rintro ⟨hv,hi⟩
  refine ⟨paddedLabel U o s L M i,(Finset.mem_filter.mp hi).2,?_⟩
  exact (label_eq ⟨i.val,hv⟩ _).mp (by rw [paddedLabel, dite_eq_left hv])

namespace Frame

variable (f : Frame s) (hs : 0 < s) (hL : 2*M ≤ L)

include hs hL in
theorem fixed_centers : f.centers (domain f.U 0 s L M) 0 = box M := by
  ext j
  rw [centers,Finset.mem_insert,Finset.mem_image]
  constructor
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact (Rotated.origin M).property
    rw [sub_zero]
    exact owner_in_box (mem_domain.mp hi).2
  intro hj
  right
  refine ⟨f.step j,?_,by rw [sub_zero, f.index_step hs]⟩
  have hh : ‖(0:Point 2)‖ + 2*(M:ℝ) ≤ L := by
    rw [norm_zero,zero_add]
    exact_mod_cast hL
  rw [domain_iff f.orthogonal hs hh, f.coord_step hs]
  have he : ((ConstructiveQFT.Model.Ising3D.ScalingLimit.latticeRadius j):ℝ) ≤ M :=
    by exact_mod_cast mem_box_iff_latticeRadius_le.mp hj
  rw [latticeRadius_cast] at he
  exact he

def fixedLabels (hs : 0 < s) (hL : 2*M ≤ L) :
    f.Label (domain f.U 0 s L M) 0 ≃ Labels M :=
  Equiv.subtypeEquiv (Equiv.refl _) (by
    intro i
    rw [f.fixed_centers hs hL]
    rfl)

theorem fixed_label (i : ↥(domain f.U 0 s L M)) :
    f.fixedLabels hs hL (f.label (domain f.U 0 s L M) 0 i) = Rotated.label f.U 0 s L M i := by
  apply Subtype.ext
  change f.index (i.val-0) = f.index i.val
  rw [sub_zero]

include hs hL in
theorem anchored_fixed (ν : CriticalState) (A : Tensor) :
    f.anchored ν (domain f.U 0 s L M) 0 A =
      Affine.cell ν (domain f.U 0 s L M) (strength ν s) (velocity A 0) 0
        (Rotated.label f.U 0 s L M) (Rotated.origin M) := by
  let D := domain f.U 0 s L M
  have h : Covariance ν D D (strength ν s) (strength ν s) (velocity A 0)
      (velocity A 0) 0 0 id (LinearIsometryEquiv.refl ℝ _) :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  funext σ
  refine h.centered (f.label D 0) (Rotated.label f.U 0 s L M)
    (f.fixedLabels hs hL) ?_ (f.origin D 0) σ
  intro P w
  have he : visible D (Rotated.label f.U 0 s L M) (P.map (f.fixedLabels hs hL).toEmbedding) =
      visible D (f.label D 0) P := by
    ext i
    simp [D,visible,← f.fixed_label hs hL]
  rw [he]
  rfl

include hs hL in
theorem anchored_padded (ν : CriticalState) (A : Tensor) :
    f.anchored ν (domain f.U 0 s L M) 0 A =
      Affine.cell ν (Grid.Box s L) (Grid.weight ν s (domain f.U 0 s L M))
        (velocity A 0) 0 (paddedLabel f.U 0 s L M) (Rotated.origin M) := by
  rw [f.anchored_fixed hs hL]
  exact padded_cell ν s _ _ (domain_subset _ _ _ _ _) _ _ label_pad _

end Frame
end StressTensor.Affine.Rotated
end
