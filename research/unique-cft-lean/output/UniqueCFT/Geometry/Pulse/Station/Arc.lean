module

public import UniqueCFT.Geometry.Pulse.Station.Bound
public import UniqueCFT.Geometry.Pulse.ArmSlice
public import UniqueCFT.Geometry.Pulse.RailFrame
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two families of semicircles in the coordinates of the initial disk

The left and right semicircles use the same trajectory. Translating
the time parameter of the sweep and reversing it for the left side
gives a common strict bound on each compact parameter interval.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Station

open Wedge Set

structure Travel (R L K : ℝ) (b c : ℝ → ℝ) : Prop where
  radius : 0 < R
  speed : 0 ≤ K
  slow : K*R < 1
  derivative : ∀ t, HasDerivAt c (2*b t) t
  lip : ∀ x y, |b x-b y| ≤ K*|x-y|
  flat : ∀ t, t ∉ Ioo 0 L → b t = 0 ∧ c t = 0

def arc (R : ℝ) (b c : ℝ → ℝ) (i : Bool) (a u : ℝ) :=
  move a (b a) (c a) (rim R i u)

def face (R : ℝ) (b c : ℝ → ℝ) (i : Bool) (a : ℝ) :=
  arc R b c i a '' Icc (-R) R

def track (R : ℝ) (b c : ℝ → ℝ) (i : Bool) (M : ℝ) :=
  {p | ∃ a ∈ Icc (-M) M, p ∈ face R b c i a}

variable {R L K M a : ℝ} {b c : ℝ → ℝ} {i : Bool}

theorem compact_face (R : ℝ) (b c : ℝ → ℝ) (i : Bool) (a : ℝ) :
    IsCompact (face R b c i a) := by
  apply isCompact_Icc.image
  unfold arc move rim
  fun_prop

private def slide (M : ℝ) (p : Point) : Point := (p.1,p.2.1+M,p.2.2)

private theorem unslide {A B : Set Point} (h : Slice.Bound B B)
    (hs : ∀ p ∈ A, slide M p ∈ B) : Slice.Bound A A := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun p hp q hq => ?_⟩
  simpa only [time,Slice.square,slide,add_sub_add_right_eq_sub] using
    h _ (hs p hp) _ (hs q hq)

private def bent (i : Bool) (M : ℝ) (b : ℝ → ℝ) (t : ℝ) :=
  orient i (b (orient i (t-M)))

private def drift (i : Bool) (M : ℝ) (c : ℝ → ℝ) (t : ℝ) :=
  c (orient i (t-M))

private theorem motion (R : ℝ) (b c : ℝ → ℝ) (i : Bool) (M a u : ℝ) :
    slide (orient i M) (arc R b c i a u) =
      cap R i (M + orient i a) (bent i M b (M + orient i a)) (drift i M c (M + orient i a)) u := by
  simp only [bent,drift,add_sub_cancel_left,orient_twice,slide,arc,move,rim,cap,Prod.mk.injEq]
  cases i <;> simp only [orient_true,orient_false,and_true,true_and]
  · constructor <;> ring
  ring

namespace Travel

variable (t : Travel R L K b c)

include t

private theorem bent_lip (i : Bool) (M x y : ℝ) :
    |bent i M b x - bent i M b y| ≤ K * |x-y| := by
  cases i
  · simpa only [bent,orient_false,neg_sub_neg,sub_sub_sub_cancel_right] using
      t.lip (-(y-M)) (-(x-M))
  simpa only [bent,orient_true,sub_sub_sub_cancel_right] using t.lip (x-M) (y-M)

private theorem derivative_drift (i : Bool) (M x : ℝ) :
    HasDerivAt (drift i M c) (2*bent i M b x) x := by
  have h := (hasDerivAt_id' x).sub_const M
  cases i
  · simpa only [bent,orient_false,mul_neg,mul_one] using!
      (t.derivative (-(x-M))).comp x h.neg
  simpa only [bent,orient_true,mul_one] using! (t.derivative (x-M)).comp x h

theorem track_bound (i : Bool) (hm : 0 < M) (hl : L < M) :
    Slice.Bound (track R b c i M) (track R b c i M) := by
  have hz : bent i M b 0 = 0 := by
    cases i
    · simp only [bent,orient_false,zero_sub,neg_neg,
        (t.flat M (fun he => hl.not_gt he.2)).1,neg_zero]
    simp only [bent,orient_true,zero_sub,
      (t.flat (-M) (fun he => (neg_nonpos.mpr hm.le).not_gt he.1)).1]
  apply unslide (M := orient i M) (capSurface_bound t.radius (add_pos hm hm) t.speed
    t.slow (t.derivative_drift i M) (t.bent_lip i M) hz i)
  rintro _ ⟨x,hx,u,hu,rfl⟩
  refine ⟨M + orient i x,?_,u,hu,(motion _ _ _ _ _ _ _).symm⟩
  cases i <;> simp only [orient_false,orient_true,mem_Icc] <;>
    constructor <;> linarith only [hx.1,hx.2]

theorem parallel (i : Bool) {x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    Slice.Bound (face R b c i x) (face R b c i y) := by
  have hm := add_pos_of_nonneg_of_pos (hx.1.trans hx.2) one_pos
  apply (t.track_bound i hm (lt_add_one L)).mono
  · exact fun _ hp => ⟨x,⟨(neg_nonpos.mpr hm.le).trans hx.1,hx.2.trans (lt_add_one _).le⟩,hp⟩
  exact fun _ hp => ⟨y,⟨(neg_nonpos.mpr hm.le).trans hy.1,hy.2.trans (lt_add_one _).le⟩,hp⟩

end Travel
end UniqueCFT.Geometry.Pulse.Station
end
