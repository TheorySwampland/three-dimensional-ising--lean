module

public import UniqueCFT.Geometry.Pulse.Station.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two facing cuts. Replacing the earlier right semicircle by the
left semicircle increases its separation from the later right one.
When both cuts coincide, the two halves lie in the same moving plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Station

open Wedge Set

variable {R L K x y u v : ℝ} {b c : ℝ → ℝ}

private theorem same_disk (R : ℝ) (b c : ℝ → ℝ) (x : ℝ) :
    Slice.Bound (face R b c false x) (face R b c true x) := by
  let B := b x
  refine ⟨1 + 2*B^2 + B^4,by positivity,?_⟩
  rintro _ ⟨u,_,rfl⟩ _ ⟨v,_,rfl⟩
  let U := u-v
  let X := -width R u-width R v
  have hs : Slice.square (arc R b c false x u) (arc R b c true x v) = U^2 + X^2 := by
    simp only [Slice.square,arc,move,rim,orient_true,orient_false,U,X]
    ring
  have ht : time (arc R b c false x u) - time (arc R b c true x v) =
      B*X + B^2*U/2 := by
    simp only [time,arc,move,rim,orient_true,orient_false,U,X,B]
    ring
  rw [ht,hs]
  linarith only [sq_nonneg (B*X - B^2*U/2),sq_nonneg (B^2*U),sq_nonneg (B*U),
    sq_nonneg (B^2*X),sq_nonneg U,sq_nonneg X]

private theorem cross_square (R : ℝ) (b c : ℝ → ℝ) (x y u v : ℝ) :
    Slice.square (arc R b c false x u) (arc R b c true y v) =
    Slice.square (arc R b c true x u) (arc R b c true y v) +
      4*width R u*(width R v + (y-x+(b y-b x)*v)) := by
  simp only [Slice.square,arc,move,rim,orient_true,orient_false]
  ring

namespace Travel

variable (t : Travel R L K b c)

include t

theorem advances (hxy : x < y) (hv : v ∈ Icc (-R) R) : 0 < y-x+(b y-b x)*v := by
  have he := mul_le_mul (t.lip y x) (abs_le.mpr hv) (abs_nonneg _) (mul_nonneg t.speed (abs_nonneg _))
  rw [← abs_mul,abs_of_pos (sub_pos.mpr hxy)] at he
  linarith only [(abs_le.mp he).1,mul_lt_mul_of_pos_right t.slow (sub_pos.mpr hxy)]

theorem cross (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) (hxy : x ≤ y) :
    Slice.Bound (face R b c false x) (face R b c true y) := by
  rcases hxy.eq_or_lt with rfl|hlt
  · exact same_disk _ _ _ _
  apply Slice.bound_of_compact (compact_face _ _ _ _ _) (compact_face _ _ _ _ _)
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  have he := t.advances hlt hv
  rw [cross_square]
  refine add_pos_of_pos_of_nonneg
    ((t.parallel true hx hy).positive (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) ?_)
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (add_nonneg (Real.sqrt_nonneg _) he.le))
  intro h
  have huv : u = v := congrArg (fun p => p.2.2) h
  subst u
  have hh := congrArg (fun p => p.2.1) h
  simp only [arc,move,rim,orient_true] at hh
  linarith only [hh,he]

end Travel
end UniqueCFT.Geometry.Pulse.Station
end
