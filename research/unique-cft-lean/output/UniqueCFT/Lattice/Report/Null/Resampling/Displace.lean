module

public import UniqueCFT.Lattice.Report.Null.Resampling.RegularEnergy
public import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut

/-! Swap a proposed word at a displaced subbox with the letters
occupying the corresponding sites in the large box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Instrument
open Projection (shift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open IsingI.Harnack (radius_triangle)
open scoped Classical

variable {Y : Type} (i : Site) {k m : ℕ}

def place (h : latticeRadius i + k ≤ m) (b : ↥(box k)) : ↥(box m) :=
  ⟨i+b.val,mem_box_iff_latticeRadius_le.mpr (by
    have ht := radius_triangle (i+b.val) i 0
    rw [sub_zero,sub_zero,add_sub_cancel_left] at ht
    have hb := mem_box_iff_latticeRadius_le.mp b.property
    omega)⟩

def portion (h : latticeRadius i + k ≤ m) (z : Word Y m) : Word Y k := z ∘ place i h

def insertAt (z : Word Y m) (u : Word Y k) : Word Y m :=
  fun b => if h : b.val-i ∈ box k then u ⟨b.val-i,h⟩ else z b

variable (hkm : latticeRadius i + k ≤ m)

theorem portion_insert (z : Word Y m) (u : Word Y k) :
    portion i hkm (insertAt i z u) = u := by
  funext b
  simp [portion,place,insertAt,b.property]

theorem insert_portion (z : Word Y m) : insertAt i z (portion i hkm z) = z := by
  funext b
  by_cases hb : b.val-i ∈ box k
  · rw [insertAt,dite_eq_left hb,portion,Function.comp_apply]
    exact congrArg z (Subtype.ext (add_sub_cancel _ _))
  simp [insertAt,hb]

theorem insert_insert (z : Word Y m) (u v : Word Y k) :
    insertAt i (insertAt i z u) v = insertAt i z v := by
  funext b
  by_cases hb : b.val-i ∈ box k <;> simp [insertAt,hb]

theorem insert_update (z : Word Y m) (u : Word Y k) (b : ↥(box k)) (c : Y) :
    insertAt i z (Function.update u b c) =
      Function.update (insertAt i z u) (place i hkm b) c := by
  funext d
  by_cases hd : d = place i hkm b
  · subst d
    simp [place,insertAt,b.property]
  rw [Function.update_of_ne hd]
  by_cases h : d.val-i ∈ box k
  · have hne : (⟨d.val-i,h⟩ : ↥(box k)) ≠ b := by
      intro he
      apply hd
      rw [←he]
      exact Subtype.ext (add_sub_cancel _ _).symm
    simp [insertAt,h,hne]
  simp [insertAt,h]

include hkm in
theorem shift_insert (x : Site → Y) (z : Word Y m) (u : Word Y k) :
    shift i (overwrite (box m) x (insertAt i z u)) =
      overwrite (box k) (shift i (overwrite (box m) x z)) u := by
  funext d
  by_cases hd : d ∈ box k
  · conv_rhs => rw [overwrite,dite_eq_left hd]
    exact (overwrite_val x (insertAt i z u) (place i hkm ⟨d,hd⟩)).trans
      (congrFun (portion_insert i hkm z u) ⟨d,hd⟩)
  by_cases ht : i+d ∈ box m <;> simp [shift,overwrite,insertAt,hd,ht]

def displaced (Y : Type) : Equiv.Perm (Word Y m × Word Y k) :=
  Function.Involutive.toPerm (fun t => (insertAt i t.1 t.2,portion i hkm t.1)) (by
    rintro ⟨z,u⟩
    simp only [insert_insert,insert_portion,portion_insert])

end UniqueCFT.Report.Null.Resampling
end
