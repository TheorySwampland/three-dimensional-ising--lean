module

public import UniqueCFT.Conformal.Modular.Inclusion.Cocycle
public import UniqueCFT.Analysis.Modular.Inclusion.Small
public import UniqueCFT.Conformal.Modular.Covariance

/-!
# The shift of a half-sided modular inclusion

Exponentiating the strip boundary gives a true group on the ambient
Hilbert space. Both original modular groups rescale this same shift.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Geometry.Wedge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : StandardSubspace E}
    (hin : N.toClosedSubmodule ≤ M.toClosedSubmodule) (hs : HalfSided M N)

def modularFlow (S : StandardSubspace E) : Flow (Motion E) where
  atTime t := unitary S t
  add := unitary_add S

include hin hs in
theorem boundary : Cocycle.Boundary (modularFlow M) (modularFlow N) := by
  intro x hx
  apply LinearIsometryEquiv.ext
  intro v
  change bottom M N (-Real.log (1 + x)) v =
    motion N (Real.log x) (bottom M N (-Real.log 2) (motion N (-Real.log x) v))
  have he := ratio_negative hin hs hx (motion N (-Real.log x) v)
  rwa [← motion_add, add_neg_cancel, motion_zero] at he

/-- The canonical translation, normalized to move the larger edge to
the smaller one at parameter one. -/
def shift : Flow (Motion E) := Cocycle.shift (boundary hin hs)

theorem shift_scale {r : ℝ} (hr : 0 < r) (t : ℝ) :
    unitary M (Real.log r) * shift hin hs t = shift hin hs (r*t) * unitary M (Real.log r) :=
  Cocycle.scale (boundary hin hs) hr t

theorem shift_scale_right {r : ℝ} (hr : 0 < r) (t : ℝ) :
    unitary N (Real.log r) * shift hin hs t = shift hin hs (r*t) * unitary N (Real.log r) :=
  Cocycle.scale_right (boundary hin hs) hr t

theorem shift_intertwine (t : ℝ) :
    shift hin hs 1 * unitary M t = unitary N t * shift hin hs 1 :=
  Cocycle.intertwine (boundary hin hs) t

theorem shift_ratio (t : ℝ) :
    unitary N (-t) * unitary M t = shift hin hs (1 - Real.exp (-t)) :=
  Cocycle.ratio_all (boundary hin hs) t

theorem shift_bottom (t : ℝ) (v : E) :
    bottom M N t v = shift hin hs (1 - Real.exp (-t)) v :=
  DFunLike.congr_fun (shift_ratio hin hs t) v

theorem shift_neg_one (v : E) :
    shift hin hs (-1) v = bottom M N (-Real.log 2) v :=
  DFunLike.congr_fun (Cocycle.shift_base (boundary hin hs)) v

theorem shift_scale_apply {r : ℝ} (hr : 0 < r) (t : ℝ) (x : E) :
    motion N (Real.log r) (shift hin hs t x) =
      shift hin hs (r*t) (motion N (Real.log r) x) :=
  DFunLike.congr_fun (shift_scale_right hin hs hr t) x

theorem shift_one (x : E) :
    shift hin hs 1 x = polar N (bottom M N (-Real.log 2) (polar N x)) := by
  have hp : 0 < (1/2 : ℝ) := by norm_num
  have he := ratio_small hin hs hp (by norm_num) x
  rw [shift_bottom hin hs, neg_neg, Real.exp_log (by norm_num),
    sub_sub_cancel] at he
  apply (motion N (Real.log (1/2))).injective
  rw [shift_scale_apply hin hs hp, mul_one]
  exact he

theorem shift_vacuum {Ω : E} (hm : ∀ t, motion M t Ω = Ω) (hn : ∀ t, motion N t Ω = Ω)
    (t : ℝ) : shift hin hs t Ω = Ω := by
  have hb : shift hin hs (-1) Ω = Ω := by rw [shift_neg_one, bottom, hm, hn]
  have he (x : ℝ) (hx : 0 < x) : shift hin hs (-x) Ω = Ω := by
    have hh := shift_scale_apply hin hs hx (-1) Ω
    rwa [hb, hn, mul_neg_one, eq_comm] at hh
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simpa only [neg_neg] using he (-t) (neg_pos.mpr ht)
  · rw [(shift hin hs).zero]
    rfl
  · apply (shift hin hs (-t)).injective
    change (shift hin hs (-t) * shift hin hs t) Ω = _
    rw [← (shift hin hs).add, neg_add_cancel, (shift hin hs).zero, he t ht]
    rfl

end UniqueCFT.Modular.Inclusion
end
