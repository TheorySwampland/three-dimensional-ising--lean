module

public import UniqueCFT.Conformal.Pressure.Budget.Rate
public import UniqueCFT.Geometry.Pulse.Short.Transport
import Mathlib.MeasureTheory.Group.Integral

/-! The localized change of frame is a Poincaré symmetry of the given
vacuum. It rescales the height of a perturbation by ρ/s and only
translates its transverse argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra
open UniqueCFT.Modular.Inclusion MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {a L ρ s x : ℝ} {i : Rails a L}
    (K : Kinematics G) (p : Platform i 128 ρ s x)

private theorem open_null (a b c : ℝ) {S : Set Point} (ho : IsOpen S) :
    IsOpen (nullMove a b c '' S) := by
  let e : Point ≃ₜ Point := {
    toFun := nullMove a b c
    invFun := nullMove (-a) (-b) (2*b*a-c)
    left_inv := fun p => by
      rw [nullMove_comp,neg_add_cancel,neg_add_cancel,show 2*b*a-c+c+2*(-b)*a = 0 by ring]
      simp [nullMove]
    right_inv := fun p => by
      rw [nullMove_comp,add_neg_cancel,add_neg_cancel,show c+(2*b*a-c)+2*b*(-a) = 0 by ring]
      simp [nullMove]
    continuous_toFun := by unfold nullMove; fun_prop
    continuous_invFun := by unfold nullMove; fun_prop }
  exact e.isOpenMap _ ho

def frame : Motion H :=
  boostAt G.vacuum (G.net.cut 0) (ρ/s) *
    Pulse.RailMotion.shift K.system (-x) (-p.B) p.offset

theorem frame_fixed : frame K p G.vacuum = G.vacuum := by
  have h : Pulse.RailMotion.shift K.system (-x) (-p.B) p.offset G.vacuum = G.vacuum :=
    Pulse.RailMotion.shift_fixes K.system _ _ _
  rw [frame,LinearIsometryEquiv.coe_mul,Function.comp_apply,h,boostAt_eq G.base]
  exact UniqueCFT.Modular.unitary_vacuum G.base.1 G.base.2 _

theorem frame_image {S : Set Point} (ho : IsOpen S) :
    conjugate (frame K p) (G.net.alg S) = G.net.alg (p.F '' S) := by
  have hh : conjugate (Pulse.RailMotion.shift K.system (-x) (-p.B) p.offset)
      (G.net.alg S) = G.net.alg (nullMove (-x) (-p.B) p.offset '' S) :=
    Pulse.RailMotion.shift_image K.system _ _ _ S ho
  rw [frame,conjugate_mul,hh,K.boost_image _ (div_pos p.room.width p.room.height)
    _ (open_null _ _ _ ho),image_image]
  rfl

include K in
theorem frame_charge {S : Set Point} (ho : IsOpen S) (hΩ : ‖G.vacuum‖ = 1) (f : Profile) :
    stepCost G.vacuum (oppositeCut G.net) (G.net.alg S) p.roof f =
      stepCost G.vacuum (oppositeCut G.net) (G.net.alg (p.F '' S)) p.h (p.move f) := by
  rw [stepCost,stepCost,← chargeAt_fixed (frame K p) hΩ (frame_fixed K p)]
  simp only [oppositeCut, frame_image K p ho, frame_image K p (isOpen_opposite _),
    p.opposite_image,p.opposite_roof]

theorem move_direction {f : Profile} (hf : Direction f) : Direction (p.move f) := by
  obtain ⟨C,hc⟩ := hf.bounded
  have hn := (div_pos p.room.width p.room.height).le
  refine ⟨fun y => mul_nonneg hn (hf.nonneg _),
    continuous_const.mul (hf.continuous.comp (continuous_id.add continuous_const)),(ρ/s)*C,
    fun y => mul_le_mul_of_nonneg_left (hc (y+x)) hn⟩

theorem move_compact {f : Profile} (hc : HasCompactSupport f) : HasCompactSupport (p.move f) := by
  refine (hc.comp_homeomorph (Homeomorph.addRight x)).mono ?_
  intro y hy
  exact fun h => hy (show (ρ/s)*f (y+x) = 0 from mul_eq_zero_of_right _ h)

theorem move_integral (f : Profile) : (∫ y, p.move f y) = (ρ/s) * ∫ y, f y := by
  simp only [Platform.move,integral_const_mul,integral_add_right_eq_self]

end UniqueCFT.Entropy.Pressure.Budget
end
