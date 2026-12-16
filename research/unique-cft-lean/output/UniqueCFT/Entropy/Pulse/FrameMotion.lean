module

public import UniqueCFT.Entropy.Pulse.Gluing
public import UniqueCFT.Geometry.Pulse.RailFrame
public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Tactic.Ring

/-! The motions needed at all word endpoints follow from a single
null-plane Weyl action and a vertical spatial reflection. The same
change of coordinates identifies the physical edges with the two
rail profiles, independently of the word. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry Geometry.Wedge Geometry.Pulse PulseWord Set

theorem railFrame_move (R a b c : ℝ) (p : Point) :
    railFrame R (move a b c p) =
      nullMove (a + R*b) b (c + R*b^2) (railFrame R p) := by
  simp only [move,railFrame,nullMove,Prod.mk.injEq,true_and]
  constructor <;> ring

theorem open_weylMove (a b : ℝ) {U : Set Point} (ho : IsOpen U) :
    IsOpen (weylMove a b '' U) := by
  have he : weylMove a b '' U = weylMove (-a) (-b) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      simpa only [mem_preimage, show weylMove (-a) (-b) (weylMove a b p) = p by
        simpa only [neg_neg] using weylMove_inv (-a) (-b) p] using hp
    · exact fun hp => ⟨_,hp,weylMove_inv _ _ _⟩
  rw [he]
  exact ho.preimage (by unfold weylMove nullMove; fun_prop)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R : ℝ}

/-- Spatial reflection about height `R/2`, preserving time. -/
structure RailMotion (N : Net H) (Ω : H) (R : ℝ) where
  op : Motion H
  fixes : op Ω = Ω
  image : ∀ U, IsOpen U → conjugate op (N.alg U) = N.alg (railFrame R '' U)

namespace RailMotion

variable (S : Wedge.System H)

/-- A central displacement corrects the phase convention in the
two-parameter Weyl motion. -/
def shift (a b c : ℝ) : Motion H :=
  S.weyl.vertical (c-a*b) * S.weyl.op a b

theorem shift_fixes (a b c : ℝ) :
    shift S a b c S.modular.vacuum = S.modular.vacuum := by
  simp only [shift, LinearIsometryEquiv.coe_mul, Function.comp_apply, S.vacuum_weyl,
    S.vacuum_vertical]

theorem shift_image (a b c : ℝ) (U : Set Point) (ho : IsOpen U) :
    conjugate (shift S a b c) (S.net.alg U) = S.net.alg (nullMove a b c '' U) := by
  rw [shift, conjugate_mul, S.weyl_image _ _ _ ho,
    S.vertical_image _ _ (open_weylMove _ _ ho), image_image]
  have he (p : Point) : nullMove 0 0 (c-a*b) (weylMove a b p) = nullMove a b c p := by
    rw [weylMove, nullMove_comp, zero_add, zero_add,
      show c-a*b+a*b+2*0*a=c by ring]
  simp only [he]

variable (V : RailMotion S.net S.modular.vacuum R)

/-- Use the Weyl action in the rail coordinates and return to the
physical disk frame by the inverse unitary. -/
def frames (h τ k : ℝ) : Frames S.net S.modular.vacuum h τ k where
  op w := V.op⁻¹ * (shift S (duration h w + R*endBend h τ k w)
    (endBend h τ k w) (endDrift h τ k w + R*(endBend h τ k w)^2) * V.op)
  fixes w := by
    have he : V.op⁻¹ S.modular.vacuum = S.modular.vacuum :=
      (congrArg (V.op⁻¹ : Motion H) V.fixes).symm.trans (V.op.symm_apply_apply _)
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, V.fixes, shift_fixes, he]
  image w U ho := by
    rw [conjugate_mul, conjugate_mul, V.image _ ho,
      shift_image _ _ _ _ _ (isOpen_railFrame _ ho), image_image]
    have he : (fun p => nullMove (duration h w + R*endBend h τ k w)
        (endBend h τ k w) (endDrift h τ k w + R*(endBend h τ k w)^2) (railFrame R p)) =
        railFrame R ∘ transport h τ k w := by
      funext p
      exact (railFrame_move _ _ _ _ _).symm
    rw [he, Set.image_comp, ← V.image _ (transport_open _ _ _ _ ho), conjugate_inv]

end RailMotion
end UniqueCFT.Entropy.Pulse
end
