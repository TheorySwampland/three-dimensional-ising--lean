module

public import UniqueCFT.Entropy.Pulse.Variation.Outside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On either rail the coordinate change from the frame of the starting
disk to the ambient frame is an affine shear. Its horizontal part is a
translation, independently of the replacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ} (s : Speed R h τ k) {l p r : Path} {f : Shape}
    {a : Rails (2*R) (duration h (l++p++r))} {x t : ℝ}

def axis (w : Path) (i : Bool) : ℝ ≃o ℝ :=
  if i then s.top w else s.bottom w

theorem axis_apply (w : Path) (i : Bool) (t : ℝ) :
    axis s w i t = t + orient i R * pathBend h τ k w t := by
  cases i <;> simp [axis,s.top_apply,s.bottom_apply,sub_eq_add_neg]

theorem axis_mark (l r : Path) (i : Bool) :
    axis s (l++r) i (duration h l) = offset R h τ k l i := by
  rw [axis_apply,bend_mark s,offset]

theorem axis_end (w : Path) (i : Bool) : axis s w i (duration h w) = offset R h τ k w i := by
  simpa only [List.append_nil] using axis_mark s w [] i

theorem axis_start (w : Path) (i : Bool) : axis s w i 0 = 0 := by
  rw [axis_apply,(before k w s.step s.shoulder s.short (mul_pos s.shoulder s.step).le).1,
    mul_zero,add_zero]

theorem axis_mem (w : Path) (i : Bool) :
    axis s w i t ∈ Icc 0 (offset R h τ k w i) ↔ t ∈ Icc 0 (duration h w) := by
  rw [mem_Icc,← axis_end s,← axis_start s w i,(axis s w i).le_iff_le,
    (axis s w i).le_iff_le,mem_Icc,axis_start]

theorem curve_axis (w : Path) (i : Bool) (t : ℝ) :
    curve s w i (axis s w i t) = orient i (R - orient i R + pathDrift h τ k w t +
      orient i R * (pathBend h τ k w t)^2) := by
  cases i <;> simp [axis,s.upperProfile_top,s.lowerProfile_bottom]
  ring

include s in
theorem trajectory_middle (l p r : Path) (ht : t ∈ Icc 0 (duration h p)) :
    pathBend h τ k (l++p++r) (t + duration h l) = endBend h τ k l + pathBend h τ k p t ∧
    pathDrift h τ k (l++p++r) (t + duration h l) =
      endDrift h τ k l + 2 * endBend h τ k l * t + pathDrift h τ k p t := by
  have hp := mul_pos s.shoulder s.step
  obtain ⟨hl,hl'⟩ := after k l s.step s.shoulder s.short (a := t + duration h l)
    (by linarith only [hp,ht.1])
  obtain ⟨hr,hr'⟩ := before k r s.step s.shoulder s.short (a := t - duration h p)
    ((sub_nonpos.mpr ht.2).trans hp.le)
  simp only [List.append_assoc,pathBend_append,pathDrift_append,add_sub_cancel_right,
    hl,hl',hr,hr',add_zero,and_self]

theorem curve_segment (l p r : Path) (i : Bool) (hx : x ∈ Icc 0 (offset R h τ k p i)) :
    curve s (l++p++r) i (x + offset R h τ k l i) =
      curve s p i x + orient i (shear R h τ k l i x) := by
  obtain ⟨t,rfl⟩ := (axis s p i).surjective x
  obtain ⟨hb,hc⟩ := trajectory_middle s l p r ((axis_mem s p i).mp hx)
  have he : axis s p i t + offset R h τ k l i =
      axis s (l++p++r) i (t + duration h l) := by
    rw [axis_apply,offset,axis_apply,hb]
    ring
  rw [he,curve_axis,curve_axis,hb,hc,shear,axis_apply]
  cases i <;> simp only [orient_true,orient_false] <;> ring

theorem displaced_segment (l p r : Path) (f : Shape) (i : Bool)
    (hx : x ∈ Icc 0 (offset R h τ k p i)) :
    displaced s l p r f i (x + offset R h τ k l i) =
      f i x + orient i (shear R h τ k l i x) := by
  rw [displaced,curve_segment s l p r i hx,add_sub_cancel_right]
  ring

variable {s}

theorem Placed.upper_segment (ha : Placed s l p r f a)
    (hx : x ∈ Icc 0 (offset R h τ k p true)) :
    a.g (x + offset R h τ k l true) = f true x + shear R h τ k l true x := by
  rw [ha.upper,displaced_segment s l p r f true hx,orient_true]

theorem Placed.lower_segment (ha : Placed s l p r f a)
    (hx : x ∈ Icc 0 (offset R h τ k p false)) :
    a.k (x + offset R h τ k l false) = -f false x + shear R h τ k l false x := by
  have he := displaced_segment s l p r f false hx
  rw [← ha.lower,Pi.neg_apply,orient_false] at he
  linarith only [he]

end UniqueCFT.Entropy.Pulse.Variation
end
