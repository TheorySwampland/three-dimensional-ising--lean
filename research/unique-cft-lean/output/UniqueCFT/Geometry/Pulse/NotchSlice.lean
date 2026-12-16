module

public import UniqueCFT.Geometry.Pulse.NotchMargin
public import UniqueCFT.Geometry.Pulse.SliceTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneously prescribe two rails, both tails, and the entire
tilted planar patch on one strict spacelike graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {a L β : ℝ} {i j : Rails a L} {w : NotchInterval i j β} {s : NotchScale w}

theorem Rails.seam_times (i : Rails a L) : Slice.TimeBound i.seams := by
  obtain ⟨B,hB⟩ := i.bounded_g
  obtain ⟨D,hD⟩ := i.bounded_k
  refine Slice.TimeBound.union ⟨B,?_⟩ ⟨D+a,?_⟩
  · rintro _ ⟨x,rfl⟩
    simp only [time,sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hB x,abs_nonneg (i.g x)]
  · rintro _ ⟨x,rfl⟩
    simp only [time,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := abs_sub (i.k x) a
    rw [abs_of_pos i.pos] at hh
    linarith only [hh,hD x,abs_nonneg (i.k x - a)]

namespace NotchBox

variable (o : NotchBox s)

def plate : Set Point := tilt s.positive w.c '' (plane '' o.window)

theorem plate_times : Slice.TimeBound o.plate := by
  refine ⟨|w.c|+72*β,?_⟩
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨h₁,_,h₂,h₃,h₄,_⟩ := o.coord hz
  simp only [time,tilt_apply,plane]
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄,le_abs_self w.c,neg_le_abs w.c,abs_nonneg w.c]

theorem plate_bound : Slice.Bound o.plate (i.seams ∪ plane '' tailWindow a L) := by
  let δ := min (min (w.m^2/2) (a*β)) (β^2)
  have hm := w.buffer
  have ha := i.pos
  have hβ := w.positive
  have hr := s.positive
  have hd : 0 < δ := by unfold δ; positivity
  refine Slice.bound_of_margin (K := 1/s.r^2) (by positivity) o.plate_times
    (i.seam_times.union (.plane_image _)) hd ?_
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩ _ ((⟨x,rfl⟩ | ⟨x,rfl⟩) | ⟨y,hy,rfl⟩)
  · by_cases he : i.g x = w.c
    · right
      have hx : (0,x,i.g x) = tilt s.positive w.c (plane ⟨x,0⟩) := by
        simp [tilt_apply,plane,he]
      dsimp only
      rw [hx]
      exact Slice.plane_bound s.positive s.shallow w.c z _
    · left
      refine ((min_le_left _ _).trans (min_le_left _ _)).trans ((o.upper_margin hz he).trans ?_)
      simp only [Slice.square,tilt_apply,plane,sub_zero]
      have hu : z.im/s.r - |i.g x-w.c| ≤ z.im/s.r + w.c - i.g x :=
        by linarith only [le_abs_self (i.g x - w.c)]
      exact add_le_add (mul_le_mul_of_nonneg_left hu (o.coord hz).1.le) le_rfl
  · exact .inl ((min_le_right _ _).trans (o.lower_margin hz x))
  · exact .inl ((min_le_left _ _).trans (o.tail_margin hz hy))

theorem slice_exists (hi : i.Guarded) :
    ∃ f : Slice, i.seams ⊆ f.graph ∧ plane '' tailWindow a L ⊆ f.graph ∧ o.plate ⊆ f.graph := by
  obtain ⟨f,hf,ht⟩ := hi.exists_slice_with_tails
  have hh := union_subset hf ht
  obtain ⟨g,hg⟩ := ((Slice.tilted_bound s.positive s.shallow w.c o.window).union
    (f.bound.mono hh hh) o.plate_bound).slice
  obtain ⟨hu,hv,hx⟩ := (and_congr_right fun _ => union_subset_iff).mp (union_subset_iff.mp hg)
  exact ⟨g,hv,hx,hu⟩

end NotchBox
end UniqueCFT.Geometry.Pulse
end
