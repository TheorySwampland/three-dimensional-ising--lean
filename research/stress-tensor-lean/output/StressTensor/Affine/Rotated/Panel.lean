module

public import StressTensor.Affine.Rotated.Offset

/-! Restrict the infinite mesh to an arbitrary observation domain. Keep
the zero label even if the central cell has empty intersection. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open QFTInfra.Foundation QFTModel.Ising3D StressTensor.Local
open scoped BigOperators

variable {s : ℕ} (f : Frame s) (D : Finset Site) (o : Site)

def centers := insert (0 : Site) (D.image fun i => f.index (i-o))

abbrev Label := ↥(f.centers D o)

def origin : f.Label D o := ⟨0, Finset.mem_insert_self _ _⟩

def label (i : ↥D) : f.Label D o :=
  ⟨f.index (i.val-o), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.property)⟩

def center (j : f.Label D o) := o + f.step j.val

def Occupied : Prop := ∃ i ∈ D, f.index (i-o) = 0

variable {D o}

theorem occupied_of_mem (ho : o ∈ D) : f.Occupied D o :=
  ⟨o,ho,by rw [sub_self,f.index_zero]⟩

theorem mem_centers (ho : f.Occupied D o) (j : Site) :
    j ∈ f.centers D o ↔ ∃ i ∈ D, f.index (i-o) = j := by
  simp only [centers, Finset.mem_insert, Finset.mem_image, or_iff_right_iff_imp]
  rintro rfl
  exact ho

theorem index_center (hs : 0 < s) (j : f.Label D o) (x : Site) :
    f.index (x - f.center D o j) = f.index (x-o) - j.val := by
  rw [center, ← sub_sub, index_sub _ hs]

theorem occupied_center (hs : 0 < s) (ho : f.Occupied D o) (j : f.Label D o) :
    f.Occupied D (f.center D o j) := by
  obtain ⟨i,hi,he⟩ := (f.mem_centers ho _).mp j.property
  exact ⟨i,hi,by rw [index_center _ hs,he,sub_self]⟩

def anchor (hs : 0 < s) (ho : f.Occupied D o) (j : f.Label D o) :
    f.Label D o ≃ f.Label D (f.center D o j) :=
  Equiv.subtypeEquiv (Equiv.subRight j.val) (by
    intro i
    rw [f.mem_centers ho, f.mem_centers (f.occupied_center hs ho j)]
    change _ ↔ ∃ a ∈ D, f.index (a - f.center D o j) = i-j.val
    simp only [index_center _ hs, sub_left_inj])

theorem anchor_label (hs : 0 < s) (ho : f.Occupied D o) (j : f.Label D o) (a : ↥D) :
    f.label D (f.center D o j) a = f.anchor hs ho j (f.label D o a) :=
  Subtype.ext (f.index_center hs j a.val)

theorem anchor_origin (hs : 0 < s) (ho : f.Occupied D o) (j : f.Label D o) :
    f.anchor hs ho j j = f.origin D (f.center D o j) := Subtype.ext (sub_self j.val)

theorem anchor_visible (hs : 0 < s) (ho : f.Occupied D o) (j : f.Label D o)
    (P : Finset (f.Label D o)) :
    visible D (f.label D (f.center D o j)) (P.map (f.anchor hs ho j).toEmbedding) =
      visible D (f.label D o) P := by
  ext a
  simp [visible, anchor_label _ hs ho j]

variable (D)

abbrev Row := Σ p : f.Offset, f.Label D p.val

def rowSite (p : f.Row D) : Site := f.center D p.1.val p.2

def footprint := Finset.univ.image (f.rowSite D)

theorem row_injective (hs : 0 < s) : Function.Injective (f.rowSite D) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ he
  have hh : (p,i.val) = (q,j.val) := f.injective_offset hs he
  obtain rfl := congrArg Prod.fst hh
  exact congrArg (Sigma.mk p) (Subtype.ext (congrArg Prod.snd hh))

theorem footprint_subset (hs : 0 < s) : D ⊆ f.footprint D := by
  intro i hi
  obtain ⟨p,j,hj⟩ := (f.representatives hs i).exists
  have he : f.index (i-p.val) = j := by
    rw [hj,add_sub_cancel_left]
    exact f.index_step hs j
  have hm : j ∈ f.centers D p.val :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hi,he⟩)
  exact Finset.mem_image.mpr ⟨⟨p,⟨j,hm⟩⟩, Finset.mem_univ _, hj.symm⟩

theorem footprint_average (hs : 0 < s) (F : Site → ℝ) :
    (𝔼 p : f.Offset, ∑ j : f.Label D p.val, F (f.center D p.val j)) =
      ((s:ℝ)^3)⁻¹ * ∑ x ∈ f.footprint D, F x := by
  rw [Fintype.expect_eq_sum_div_card, f.card_offsets hs, Nat.cast_pow, div_eq_inv_mul,
    footprint, Finset.sum_image (f.row_injective D hs).injOn, Fintype.sum_sigma]
  rfl

end StressTensor.Affine.Rotated.Frame
end
