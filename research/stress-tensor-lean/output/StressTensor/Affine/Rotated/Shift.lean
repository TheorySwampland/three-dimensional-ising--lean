module

public import StressTensor.Affine.Rotated.Column
public import StressTensor.Affine.Exchange.Shift

/-! Translate the two grids and the spin stencil together. Rotation
does not act on the spin measure in these identities. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open Exchange (Reading grid double_relabel visible_map centered_shift translate_cancel)

variable {s : ℕ} (f : Frame s) (ν : CriticalState) (D : Finset Site) (x y : Site)

theorem centers_add (j : Site) :
    j ∈ f.centers D x ↔ j ∈ f.centers (translate y D) (x+y) := by
  simp only [centers, Finset.mem_insert, Finset.mem_image, mem_translate]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z+y,by simpa using hz,by rw [add_sub_add_right_eq_sub]⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨z-y,hz,by rw [sub_sub, add_comm y x]⟩

def addedLabel : f.Label D x ≃ f.Label (translate y D) (x+y) :=
  Equiv.subtypeEquiv (Equiv.refl _) (f.centers_add D x y)

theorem added_label (i : ↥D) :
    f.label (translate y D) (x+y) (shiftIndex D y i) = f.addedLabel D x y (f.label D x i) := by
  apply Subtype.ext
  change f.index (i.val+y-(x+y)) = f.index (i.val-x)
  rw [add_sub_add_right_eq_sub]

variable (b : ℝ) (A : Tensor)

theorem row_shift :
    shiftReading y (f.row ν D b A x) =
      f.cross ν (translate y D) b (x+y) y (velocity A y) := by
  funext σ
  let p := f.label D x
  let q := Affine.label D s 0
  let p' := f.label (translate y D) (x+y)
  let q' := Affine.label (translate y D) s y
  let g := f.addedLabel D x y
  let h := shiftLabel D s y
  have hp (i) : p' (shiftIndex D y i) = g (p i) := f.added_label _ _ _ i
  have hq (i) : q' (shiftIndex D y i) = h (q i) := (label_shift _ _ _ i).symm
  refine double_relabel (grid ν D (fun _ => b) p q)
    (grid ν (translate y D) (fun _ => b) p' q') g h
    (u := velocity A 0) (v := velocity A y) (σ := fun z => σ (z+y)) (τ := σ)
    ?_ (f.origin D x) (Affine.origin D s 0)
  intro P Q
  simp only [grid, centered_shift ν D y, Finset.map_inter,
    visible_map p p' _ g hp, visible_map q q' _ h hq]

theorem cross_recenter :
    f.cross ν D b x y (velocity A y) =
      shiftReading y (f.row ν (translate (-y) D) b A (x-y)) := by
  rw [f.row_shift, translate_cancel, sub_add_cancel]

def anchored : Reading :=
  Affine.cell ν D (strength ν s) (velocity A x) 0 (f.label D x) (f.origin D x)

theorem anchored_local : SpinLocal D (f.anchored ν D x A) := cell_local _ _ _ _ _ _ _

theorem anchored_shift : shiftReading x (f.anchored ν D 0 A) =
    f.anchored ν (translate x D) x A := by
  have hl : ∀ j, j ∈ f.centers D 0 ↔ j ∈ f.centers (translate x D) x := by
    simpa only [zero_add] using f.centers_add D 0 x
  let e : f.Label D 0 ≃ f.Label (translate x D) x := Equiv.subtypeEquiv (Equiv.refl _) hl
  have he (i : ↥D) : f.label (translate x D) x (shiftIndex D x i) = e (f.label D 0 i) := by
    apply Subtype.ext
    change f.index (i.val+x-x) = f.index (i.val-0)
    rw [add_sub_cancel_right,sub_zero]
  funext σ
  have hu : (fun i => velocity A 0 (i-x)) = velocity A x := by
    funext i
    simp only [velocity, sub_zero]
  have h := (shift_covariance ν (strength ν s) (velocity A 0) 0 D x).centered
    (f.label D 0) (f.label (translate x D) x) e (by
      intro P w
      apply select_reindex
      intro i
      simp [visible,he]) (f.origin D 0) σ
  rw [hu] at h
  exact h

end StressTensor.Affine.Rotated.Frame
end
