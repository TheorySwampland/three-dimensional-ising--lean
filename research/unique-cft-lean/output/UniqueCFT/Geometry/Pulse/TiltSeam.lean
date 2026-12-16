module

public import UniqueCFT.Geometry.Pulse.SeamSlice
public import UniqueCFT.Geometry.Pulse.SliceNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first seam in the nearby tilted plane

Each projected disk has lower endpoint at height zero. Its upper
endpoint is the scaled height above the chosen level. The full family
admits a common strictly spacelike graph adapted to a local window.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Metric Set

variable {r d a L M : ℝ} {s : Rails a L}

theorem tilt_first (hr : 0 < r) (d x y : ℝ) :
    (tilt hr d).symm (0,x,y) = (0,x,r*(y-d)) := by
  change (0/r,x,r*(y-d)) = _
  rw [zero_div]

theorem tilt_shadow (hr : 0 < r) {x y : ℝ} (hd : d ≤ y)
    {z : ℂ} (hz : z ∈ shadow ((tilt hr d).symm (0,x,y))) :
    |z.re - x| ≤ r*(y-d)/2 ∧ 0 ≤ z.im/r ∧ z.im/r ≤ y-d := by
  rw [tilt_first,shadow,mem_closedBall,dist_eq_norm] at hz
  have hx := (Complex.abs_re_le_norm _).trans hz
  have hy := (Complex.abs_im_le_norm _).trans hz
  have he := div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hd)) zero_le_two
  simp only [Complex.sub_re, Complex.sub_im, time,position,sub_zero,zero_add,abs_of_nonneg he]
    at hx hy
  refine ⟨hx,div_nonneg (by linarith only [(abs_le.mp hy).1]) hr.le,?_⟩
  rw [div_le_iff₀ hr]
  linarith only [(abs_le.mp hy).2]

namespace Rails

theorem Guarded.first_slice (hs : s.Guarded) (hr : 0 < r) (d : ℝ) :
    ∃ f : Slice, (tilt hr d).symm '' s.firstEdge ⊆ f.graph := by
  obtain ⟨C,hC⟩ := hs.upper
  refine Slice.minkowski (sq_nonneg (r*C)) ?_
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩ _ ⟨_,⟨y,rfl⟩,rfl⟩
  rw [tilt_first,tilt_first]
  have he := pow_le_pow_left₀ (abs_nonneg _) (hC x y) 2
  rw [sq_abs,mul_pow,sq_abs] at he
  simp only [time, sub_self, zero_mul, zero_add, sub_zero]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg r),sq_nonneg (r*(s.g x - s.g y))]

theorem Guarded.fit_first (hs : s.Guarded) (hr : 0 < r) (hd : ∀ x, d ≤ s.g x)
    (ht : ∀ x, r*(s.g x-d)/2 ≤ M) {B K : Set ℂ}
    (ho : IsOpen B) (hk : IsCompact K) (hi : K ⊆ B)
    (ha : ∀ x, ∀ z ∈ shadow ((tilt hr d).symm (0,x,s.g x)),
      ∀ y ∈ K, dist z y ≤ 2*M → z ∈ B) :
    ∃ f : Slice, (tilt hr d).symm '' s.firstEdge ⊆ f.graph ∧
      {q ∈ f.graph | ∃ p ∈ develop K, ¬spacelike p q} ⊆ develop B := by
  obtain ⟨f,hf⟩ := hs.first_slice hr d
  have hu (x : ℝ) := div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr (hd x))) zero_le_two
  refine f.fit_near hf ((tilt hr d).symm.isClosedMap _ s.closed_firstEdge)
    ((hu 0).trans (ht 0)) ?_ ho hk hi ?_
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    rw [tilt_first]
    simp only [time,sub_zero,abs_of_nonneg (hu x)]
    exact ht x
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ha x

end Rails
end UniqueCFT.Geometry.Pulse
end
