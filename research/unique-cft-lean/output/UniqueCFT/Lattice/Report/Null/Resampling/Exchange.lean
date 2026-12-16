module

public import UniqueCFT.Lattice.Report.Null.Resampling.Definition
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Exchange the old letters in a small box with the proposed new
letters. This is an involution on pairs of whole-box and small-box
words. The exterior for the second sampling is unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Instrument
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical

variable {Y : Type} {i j : ℕ}

theorem included (hij : i ≤ j) : box i ⊆ box j :=
  fun _ hb => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hb).trans hij)

def embed (hij : i ≤ j) (b : ↥(box i)) : ↥(box j) := ⟨b.val,included hij b.property⟩

def part (hij : i ≤ j) (z : Word Y j) : Word Y i := z ∘ embed hij

def renew (z : Word Y j) (u : Word Y i) : Word Y j :=
  fun b => if h : b.val ∈ box i then u ⟨b.val,h⟩ else z b

theorem part_renew (hij : i ≤ j) (z : Word Y j) (u : Word Y i) :
    part hij (renew z u) = u := by
  funext b
  simp [part,embed,renew,b.property]

theorem renew_part (hij : i ≤ j) (z : Word Y j) : renew z (part hij z) = z := by
  funext b
  by_cases hb : b.val ∈ box i <;> simp [part,embed,renew,hb]

theorem renew_renew (z : Word Y j) (u v : Word Y i) : renew (renew z u) v = renew z v := by
  funext b
  by_cases hb : b.val ∈ box i <;> simp [renew,hb]

theorem renew_update (hij : i ≤ j) (z : Word Y j) (u : Word Y i) (b : ↥(box i)) (c : Y) :
    renew z (Function.update u b c) = Function.update (renew z u) (embed hij b) c := by
  funext d
  by_cases hd : d = embed hij b
  · subst d
    simp [renew,embed,b.property]
  rw [Function.update_of_ne hd]
  by_cases h : d.val ∈ box i
  · have hne : (⟨d.val,h⟩ : ↥(box i)) ≠ b :=
      fun he => hd (Subtype.ext (congrArg (fun r : ↥(box i) => r.val) he))
    simp [renew,h,hne]
  simp [renew,h]

theorem overwrite_renew (hij : i ≤ j) (x : Site → Y) (z : Word Y j) (u : Word Y i) :
    overwrite (box j) x (renew z u) =
      overwrite (box i) (overwrite (box j) x z) u := by
  funext d
  by_cases hd : d ∈ box i
  · simp [overwrite,renew,hd,included hij hd]
  by_cases he : d ∈ box j <;> simp [overwrite,renew,hd,he]

def exchange (hij : i ≤ j) (Y : Type) : Equiv.Perm (Word Y j × Word Y i) :=
  Function.Involutive.toPerm (fun t => (renew t.1 t.2,part hij t.1)) (by
    rintro ⟨z,u⟩
    simp only [renew_renew,renew_part,part_renew])

end UniqueCFT.Report.Null.Resampling
end
