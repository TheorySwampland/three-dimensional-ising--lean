module

public import StressTensor.Affine.Rotated.Panel
public import StressTensor.Affine.Exchange.Include

/-! The geometric data needed by the local score estimates. Even a
truncated rotated tile lies in the required axial neighborhood. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {s : ℕ} (f : Frame s) {D E : Finset Site}

theorem origin_radius (hs : 0 < s) (x : Site) (i : ↥D)
    (h : f.label D x i = f.origin D x) : latticeRadius (i.val-x) ≤ s :=
  f.index_radius hs _ (congrArg Subtype.val h)

theorem label_radius (hs : 0 < s) (x : Site) (i : ↥D) :
    latticeRadius (i.val - f.center D x (f.label D x i)) ≤ s :=
  f.index_radius hs _ (by rw [f.index_center hs]; exact sub_self _)

variable (h : E ⊆ D) (x : Site)

theorem centers_included (h : E ⊆ D) (x : Site) : f.centers E x ⊆ f.centers D x :=
  Finset.insert_subset_insert _ (Finset.image_mono _ h)

def labelEmbedding (h : E ⊆ D) (x : Site) : f.Label E x ↪ f.Label D x :=
  ⟨fun i => ⟨i.val,f.centers_included h x i.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun i : f.Label D x => i.val) he)⟩

@[simp] theorem labelEmbedding_origin :
    f.labelEmbedding h x (f.origin E x) = f.origin D x := rfl

@[simp] theorem labelEmbedding_label (i : ↥E) :
    f.labelEmbedding h x (f.label E x i) = f.label D x ⟨i.val,h i.property⟩ := rfl

theorem visible_restrict (P : Finset (f.Label D x)) (i : ↥E) :
    (⟨i.val,h i.property⟩ : ↥D) ∈ visible D (f.label D x) P ↔
      i ∈ visible E (f.label E x) (Exchange.restrictMask (f.labelEmbedding h x) P) := by
  simp [visible]

end StressTensor.Affine.Rotated.Frame
end
