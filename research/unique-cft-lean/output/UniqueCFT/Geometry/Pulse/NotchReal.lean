module

public import UniqueCFT.Geometry.Pulse.NotchSlice
public import UniqueCFT.Geometry.Pulse.NotchShadow
public import UniqueCFT.Geometry.Pulse.FlatFace
import Mathlib.Tactic.Linarith

/-! An actual local opening for one bounded lift on a flat interval.
The old rails, the intact tails and the comparison patch are all
realized in the same frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.NotchBox

open Wedge Set

variable {a L β : ℝ} {i j : Rails a L} {w : NotchInterval i j β} {s : NotchScale w}
    (o : NotchBox s) {z : ℂ}

theorem first_coord (hz : z ∈ o.window) : s.r*z.im ∈ Ioo 0 a := by
  obtain ⟨h₁,_,h₂,_⟩ := o.coord hz
  exact ⟨h₁,by linarith only [h₂,w.diameter,w.positive]⟩

theorem fits {f : Slice} (hf : i.seams ⊆ f.graph) (ht : o.plate ⊆ f.graph) :
    tilt s.positive w.c '' develop o.window ⊆ i.capped := by
  let T := tilt s.positive w.c
  have ho := T.isOpenMap _ (isOpen_develop o.window_open)
  have he (z : ℂ) (hz : z ∈ o.window) : T (plane z) ∈ i.channel :=
    Rails.graph_channel hf (ht (mem_image_of_mem T (mem_image_of_mem _ hz))) (o.first_coord hz)
  apply i.subset_capped ho
  · apply i.subset_channel ho
    · rintro _ ⟨p,hp,rfl⟩
      exact o.first_coord (hp (otherFoot_mem p))
    · intro p hp x
      exact Flat.spacelike_in_frame (tilt_spacelike s.positive w.c) hp fun z hz =>
        i.test_upper (he z hz) x
    · intro p hp x
      exact Flat.spacelike_in_frame (tilt_spacelike s.positive w.c) hp fun z hz =>
        i.test_lower (he z hz) x
  intro p hp q hq
  refine Flat.spacelike_in_frame (tilt_spacelike s.positive w.c) hp
    (fun z hz => space_symm (spacelike_of_shadow hq (fun y hy => space_symm ?_)))
  have hm : 0 < min (w.m^2/2) (a*β) :=
    lt_min (half_pos (sq_pos_of_pos w.buffer)) (mul_pos i.pos w.positive)
  exact hm.trans_le (o.tail_margin hz hy)

theorem upper_reflected (hz : z ∈ o.window) (x : ℝ) :
    spacelike (tilt s.positive w.c (plane z)) (0,x,w.c+|i.g x-w.c|) := by
  simp only [spacelike,tilt_apply,plane,sub_zero]
  rw [show z.im/s.r+w.c - (w.c+|i.g x-w.c|) = z.im/s.r - |i.g x-w.c| by ring]
  by_cases he : i.g x = w.c
  · rw [he,sub_self,abs_zero,sub_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos (o.coord hz).1 (o.coord hz).2.2.2.1) (sq_nonneg _)
  exact (half_pos (sq_pos_of_pos w.buffer)).trans_le (o.upper_margin hz he)

theorem reflected_inside :
    tilt s.positive w.c '' develop o.window ⊆ region (fun x => w.c+|i.g x-w.c|) := by
  let g := fun x => w.c+|i.g x-w.c|
  apply Subset.trans _ (tilt_inside s.positive w.c g)
  apply image_mono
  apply develop_mono
  intro z hz
  exact mem_region_of_spacelike (g := g) (c := w.c+|0-w.c|) (L := L)
    (continuous_const.add (i.g_cont.sub continuous_const).abs)
    (fun x hx => by unfold g; rw [i.g_out _ hx])
    (o.coord hz).1 (o.upper_reflected hz)

def realize (hi : i.Guarded) : NotchPatch i j := by
  let f := (o.slice_exists hi).choose
  have hf := (o.slice_exists hi).choose_spec
  exact {
    frame := tilt s.positive w.c
    space := tilt_spacelike s.positive w.c
    window := o.window
    opening := o.opening
    window_open := o.window_open
    opening_open := o.opening_open
    hole_exists := o.opening_exists
    core_exists := o.core_exists
    inside := o.inside
    shoulder := fun _ hz hp => o.shoulder hz (pos_of_mul_pos_right hp s.positive.le)
    fits := o.fits hf.1 hf.2.2
    fixed := w.fixed
    changed := fun _ hx => o.projection_closed hx
    strict := fun _ hx _ hq hn => o.projection_open hx hq hn
    slice := f
    seams := hf.1
    tails := hf.2.1
    tilted := (image_mono (image_mono o.inside)).trans hf.2.2 }

end UniqueCFT.Geometry.Pulse.NotchBox
end
