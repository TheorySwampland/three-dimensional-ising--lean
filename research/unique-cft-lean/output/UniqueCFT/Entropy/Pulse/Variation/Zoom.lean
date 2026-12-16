module

public import UniqueCFT.Entropy.Pulse.Variation.Place
public import UniqueCFT.Geometry.Wedge.Boost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Center the flat part in the frame of the first marked disk.
The full coordinate change depends on the enclosing word, but the
change on the middle piece is identical in the two placements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord Set

def zoom (R : ℝ) (i : Bool) (x c t : ℝ) (p : Point) : Point :=
  boost t (R - orient i p.2.2,p.2.1-x,orient i (R-p.1)-c)

def unzoom (R : ℝ) (i : Bool) (x c t : ℝ) (p : Point) : Point :=
  (R - orient i (p.2.2/t+c),p.2.1+x,orient i (R-p.1*t))

def lens (R h τ k : ℝ) (l : Path) (i : Bool) (x c t : ℝ) (p : Point) : Point :=
  zoom R i x c t (move (-duration h l) (-endBend h τ k l)
    (2*endBend h τ k l*duration h l - endDrift h τ k l) (railFrame R p))

def focus (x c t : ℝ) (f : Profile) : Profile := fun y => t * (f (y+x)-c)

def backdrop (R h τ k : ℝ) (l : Path) (i : Bool) (g : Profile) : Profile :=
  fun y => g (y + offset R h τ k l i) - orient i (shear R h τ k l i y)

variable {R h τ k t : ℝ} (i : Bool) (x c : ℝ)

theorem zoom_unzoom (ht : 0 < t) (p : Point) :
    zoom R i x c t (unzoom R i x c t p) = p := by
  simp only [zoom,unzoom,boost,orient_twice,sub_sub_cancel,add_sub_cancel_right,
    mul_div_cancel_right₀ _ ht.ne',mul_div_cancel₀ _ ht.ne']

theorem unzoom_zoom (ht : 0 < t) (p : Point) :
    unzoom R i x c t (zoom R i x c t p) = p := by
  simp only [zoom,unzoom,boost,orient_twice,sub_sub_cancel,sub_add_cancel,
    mul_div_cancel_left₀ _ ht.ne',div_mul_cancel₀ _ ht.ne']

theorem lens_place (R h τ k : ℝ) (l : Path) (i : Bool) (x c t : ℝ) (p : Point) :
    lens R h τ k l i x c t (railFrame R (transport h τ k l p)) = zoom R i x c t p := by
  rw [lens,railFrame_twice,transport,move_inv]

def zoomEquiv (R : ℝ) (i : Bool) (x c : ℝ) (ht : 0 < t) : Point ≃ₜ Point where
  toFun := zoom R i x c t
  invFun := unzoom R i x c t
  left_inv := unzoom_zoom i x c ht
  right_inv := zoom_unzoom i x c ht
  continuous_toFun := by unfold zoom boost; fun_prop
  continuous_invFun := by unfold unzoom; fun_prop

theorem zoom_spacelike (ht : 0 < t) (p q : Point) :
    spacelike (zoom R i x c t p) (zoom R i x c t q) ↔ spacelike p q := by
  cases i <;> simp only [spacelike,zoom,boost,orient_true,orient_false,← sub_div,← mul_sub,
    div_mul_eq_mul_div,← mul_assoc,mul_div_cancel_right₀ _ ht.ne'] <;> ring_nf

end UniqueCFT.Entropy.Pulse.Variation
end
