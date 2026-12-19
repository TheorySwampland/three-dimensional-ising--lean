module

public import StressTensor.IsingIII.RealTime.Oscillation.Field.Row
public import StressTensor.IsingIII.RealTime.Oscillation.Operator.Shift
import Mathlib.Tactic.Abel

/-! Translation covariance on the original common smooth domain. The
bounded row identity lets one pass through both sums without any
uniform bound on the unbounded field itself. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.PointMatrix

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped InnerProductSpace Topology ContDiff SchwartzMap

variable {R : WightmanFamily 2} (P : PointMatrix R) {x : GNS.space R}

theorem smooth_map {V : GNS.space R →L[ℂ] GNS.space R}
    (hv : PreservesTime (evolution R) V) (hx : Smooth R x) : Smooth R (V x) := by
  unfold Smooth SmoothVector
  simp_rw [← hv _ _]
  exact (V.restrictScalars ℝ).contDiff.comp hx

theorem field_intertwine (f g : 𝓢(Point 2, ℂ)) (V : GNS.space R →L[ℂ] GNS.space R)
    (hv : PreservesTime (evolution R) V)
    (he : ∀ m n z, V (P.smear f m n z) = P.smear g m n (V z)) (hx : Smooth R x) :
    V (P.field f x) = P.field g (V x) := by
  refine Band.eq_of_proj (spectrum R) fun m => ?_
  rw [Band.proj_commute hv, P.field_row f hx, P.field_row g (smooth_map hv hx),
    P.row_intertwine f g V he]

theorem smear_time (f : 𝓢(Point 2, ℂ)) (s : ℝ) (m n : ℕ) (z : GNS.space R) :
    (evolution R).U s (P.smear f m n z) =
      P.smear (f.compSubConstCLM ℂ (s • Diamond.time)) m n ((evolution R).U s z) :=
  Oscillation.operator_time (spectrum R) m n _ (P.continuous m n) (fun y => P.bound y m n) f s z

theorem field_time (f : 𝓢(Point 2, ℂ)) (s : ℝ) (hx : Smooth R x) :
    (evolution R).U s (P.field f x) =
      P.field (f.compSubConstCLM ℂ (s • Diamond.time)) ((evolution R).U s x) :=
  P.field_intertwine f _ _ (Band.time_time _ s) (P.smear_time f s) hx

theorem smear_space (f : 𝓢(Point 2, ℂ)) (a : Place) (V : GNS.space R →L[ℂ] GNS.space R)
    (hv : PreservesTime (evolution R) V)
    (hA : ∀ y m n z, V (P.block y m n z) = P.block (y+a) m n (V z))
    (m n : ℕ) (z : GNS.space R) :
    V (P.smear f m n z) = P.smear (f.compSubConstCLM ℂ (Plane.join 0 a)) m n (V z) :=
  Oscillation.operator_space (spectrum R) m n _ (P.continuous m n) (fun y => P.bound y m n)
    f a V hv (fun y => hA y m n) z

/-- Any bounded spatial implementer commuting with physical time passes
through the full series. In particular this applies to a unitary. -/
theorem field_space (f : 𝓢(Point 2, ℂ)) (a : Place) (V : GNS.space R →L[ℂ] GNS.space R)
    (hv : PreservesTime (evolution R) V)
    (hA : ∀ y m n z, V (P.block y m n z) = P.block (y+a) m n (V z))
    (hx : Smooth R x) :
    V (P.field f x) = P.field (f.compSubConstCLM ℂ (Plane.join 0 a)) (V x) :=
  P.field_intertwine f _ V hv (P.smear_space f a V hv hA) hx

theorem translation_preserves (R : WightmanFamily 2) (a : Point 2) :
    PreservesTime (evolution R) (GNS.translation R a) := by
  intro t z
  rw [evolution, GNS.timeGroup_apply, GNS.timeGroup_apply, ← ContinuousLinearMap.comp_apply,
    ← GNS.translation_add, ← ContinuousLinearMap.comp_apply, ← GNS.translation_add,
    add_comm a]

/-- The sole spatial covariance condition on the unsmeared matrices.
Only the original magnetic translations occur here. -/
def Spatial (P : PointMatrix R) : Prop :=
  ∀ (a y : Place) (m n : ℕ) (z : GNS.space R),
    GNS.translation R (Plane.join 0 a) (P.block y m n z) =
      P.block (y+a) m n (GNS.translation R (Plane.join 0 a) z)

theorem split_translation (R : WightmanFamily 2) (a : Point 2) (z : GNS.space R) :
    GNS.translation R a z =
      (evolution R).U (a 0) (GNS.translation R (Plane.join 0 (Plane.foot a)) z) := by
  have he : a 0 • Diamond.time + Plane.join 0 (Plane.foot a) = a :=
    (add_comm _ _).trans ((Oscillation.join_clock (Plane.foot a) (a 0)).trans (Plane.join_foot a))
  rw [evolution, GNS.timeGroup_apply, ← ContinuousLinearMap.comp_apply, ← GNS.translation_add, he]

theorem split_test (a : Point 2) (f : 𝓢(Point 2, ℂ)) :
    (f.compSubConstCLM ℂ (Plane.join 0 (Plane.foot a))).compSubConstCLM ℂ
      (a 0 • Diamond.time) = f.compSubConstCLM ℂ a := by
  have he : a 0 • Diamond.time + Plane.join 0 (Plane.foot a) = a :=
    (add_comm _ _).trans ((Oscillation.join_clock (Plane.foot a) (a 0)).trans (Plane.join_foot a))
  ext y
  rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.compSubConstCLM_apply, sub_sub, he]

theorem smear_translation (hP : P.Spatial) (f : 𝓢(Point 2, ℂ)) (a : Point 2)
    (m n : ℕ) (z : GNS.space R) :
    GNS.translation R a (P.smear f m n z) =
      P.smear (f.compSubConstCLM ℂ a) m n (GNS.translation R a z) := by
  rw [split_translation, P.smear_space f (Plane.foot a) _ (translation_preserves R _)
    (hP (Plane.foot a)), P.smear_time, split_test, ← split_translation]

theorem field_translation (hP : P.Spatial) (f : 𝓢(Point 2, ℂ)) (a : Point 2)
    (hx : Smooth R x) :
    GNS.translation R a (P.field f x) =
      P.field (f.compSubConstCLM ℂ a) (GNS.translation R a x) :=
  P.field_intertwine f _ _ (translation_preserves R a) (P.smear_translation hP f a) hx

end StressTensor.IsingIII.RealTime.PointMatrix
end
