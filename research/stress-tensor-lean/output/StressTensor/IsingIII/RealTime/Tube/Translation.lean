module

public import StressTensor.IsingIII.RealTime.Tube.Geometry

/-! The complex translation on the original magnetic GNS space.
The imaginary displacement uses its own future Hamiltonian. Real and
imaginary parts commute, and the full displacement law follows from
the one-variable spectral continuation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Tube

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

variable (R : WightmanFamily 2) {z w : PointC} {a b : Point 2} {t : ℝ} {u : ℂ}

/-- Heat for one unit of time along the specified future displacement.
The value outside the closed future cone is irrelevant. -/
def damping (a : Point 2) : GNS.space R →L[ℂ] GNS.space R := by
  classical
  exact if ha : a ∈ closedFutureCone 2 then (axis R a ha).act Complex.I else 0

theorem damping_eq (ha : a ∈ closedFutureCone 2) :
    damping R a = (axis R a ha).act Complex.I := by
  rw [damping, dite_eq_left ha]

theorem damping_zero (x : GNS.space R) : damping R 0 x = x := by
  rw [damping_eq R future_zero]
  exact continuation_vacuum (positiveSpectrum R 0 future_zero)
    (fun t => by simp [GNS.timeGroup_apply, GNS.translation_zero])
    (z := Complex.I) (by simp)

theorem damping_add (ha : a ∈ closedFutureCone 2) (hb : b ∈ closedFutureCone 2)
    (x : GNS.space R) : damping R (a+b) x = damping R a (damping R b x) := by
  rw [damping_eq R (future_add ha hb), damping_eq R ha, damping_eq R hb]
  exact (axis_sum R a b ha hb (future_add ha hb) (by simp : 0 ≤ Complex.I.im) x).symm

theorem damping_translation (ha : a ∈ closedFutureCone 2) (b : Point 2) (x : GNS.space R) :
    damping R a (GNS.translation R b x) = GNS.translation R b (damping R a x) := by
  rw [damping_eq R ha]
  exact axis_translation R a ha (by simp : 0 ≤ Complex.I.im) b x

theorem damping_smul (ha : a ∈ closedFutureCone 2) (ht : 0 ≤ t) (x : GNS.space R) :
    damping R (t • a) x = (axis R a ha).act (vertical t) x := by
  rcases ht.eq_or_lt with he | hp
  · subst t
    rw [zero_smul, damping_zero]
    simpa only [vertical, Complex.ofReal_zero, zero_mul] using!
      (continuation_zero (positiveSpectrum R a ha) x).symm
  have hb := Diamond.Future.closed_smul ha hp.le
  rw [damping_eq R hb]
  refine ((axis R (t • a) hb).upper x).unique (((axis R a ha).upper x).scale hp) ?_
    (by simp : 0 ≤ Complex.I.im)
  intro s
  rw [axis_real, ← Complex.ofReal_mul, axis_real, smul_smul, mul_comm]

/-- Complex spacetime evolution. Its norm and composition laws below
are asserted only on the physical closed tube. -/
def Z (z : PointC) : GNS.space R →L[ℂ] GNS.space R :=
  (GNS.translation R (realPart z)).comp (damping R (imagPart z))

theorem Z_eq (hz : z ∈ closed) (x : GNS.space R) :
    Z R z x = GNS.translation R (realPart z) ((heat R (imagPart z) hz).T 1 x) := by
  change imagPart z ∈ closedFutureCone 2 at hz
  rw [Z, ContinuousLinearMap.comp_apply, damping_eq R hz, ← axis_vertical]
  simp [vertical]

theorem norm_Z (hz : z ∈ closed) (x : GNS.space R) : ‖Z R z x‖ ≤ ‖x‖ := by
  rw [Z_eq R hz, GNS.norm_translation]
  exact (heat R (imagPart z) hz).contract _ zero_le_one _

theorem opNorm_Z (hz : z ∈ closed) : ‖Z R z‖ ≤ 1 :=
  (Z R z).opNorm_le_bound zero_le_one fun x => (norm_Z R hz x).trans_eq (one_mul _).symm

theorem Z_real (a : Point 2) (x : GNS.space R) :
    Z R (realPoint a) x = GNS.translation R a x := by
  rw [Z, ContinuousLinearMap.comp_apply, realPart_real, imagPart_real, damping_zero]

theorem Z_zero (x : GNS.space R) : Z R 0 x = x := by
  have he : realPoint 0 = 0 := by ext i; simp [realPoint]
  simpa only [he, GNS.translation_zero, one_apply_eq_self] using Z_real R 0 x

theorem Z_vacuum (hz : z ∈ closed) : Z R z (GNS.vacuum R) = GNS.vacuum R := by
  rw [Z_eq R hz]
  change imagPart z ∈ closedFutureCone 2 at hz
  rw [heat_vacuum R (imagPart z) hz zero_le_one, GNS.translation_vacuum]

theorem Z_axis (ha : a ∈ closedFutureCone 2) (hu : 0 ≤ u.im) (x : GNS.space R) :
    Z R (ray a u) x = (axis R a ha).act u x := by
  rw [Z, ContinuousLinearMap.comp_apply, realPart_ray, imagPart_ray, damping_smul R ha hu,
    ← axis_real R a ha]
  have he : (u.re : ℂ) + vertical u.im = u := Complex.re_add_im u
  exact (continuation_add (positiveSpectrum R a ha) (by simp : 0 ≤ (u.re : ℂ).im)
    (by simpa using hu : 0 ≤ (vertical u.im).im) x).symm.trans (congrArg
      (fun w => (axis R a ha).act w x) he)

theorem Z_time (hu : 0 ≤ u.im) (x : GNS.space R) :
    Z R (timeAxis u) x = continuation (positiveSpectrum R Diamond.time time_future) u x :=
  Z_axis R time_future hu x

theorem Z_heat (ht : 0 ≤ t) (x : GNS.space R) :
    Z R (timeAxis (vertical t)) x = (timeHeat R).T t x :=
  Z_time R (u := vertical t) (by simpa using ht) x

theorem Z_add (hz : z ∈ closed) (hw : w ∈ closed) (x : GNS.space R) :
    Z R (z+w) x = Z R z (Z R w x) := by
  simp only [Z, ContinuousLinearMap.comp_apply, realPart_add, imagPart_add,
    GNS.translation_add, damping_add R hz hw, damping_translation R hz]

theorem Z_comp (hz : z ∈ closed) (hw : w ∈ closed) :
    Z R (z+w) = (Z R z).comp (Z R w) :=
  ContinuousLinearMap.ext (Z_add R hz hw)

theorem Z_commute (hz : z ∈ closed) (hw : w ∈ closed) (x : GNS.space R) :
    Z R z (Z R w x) = Z R w (Z R z x) := by
  rw [← Z_add R hz hw, ← Z_add R hw hz, add_comm]

theorem Z_translation (hz : z ∈ closed) (a : Point 2) (x : GNS.space R) :
    Z R z (GNS.translation R a x) = GNS.translation R a (Z R z x) := by
  rw [← Z_real R a, Z_commute R hz (real_closed a), Z_real]

theorem Z_preserves (hz : z ∈ closed) :
    PreservesTime (GNS.timeGroup R Diamond.time) (Z R z) := by
  intro s x
  rw [GNS.timeGroup_apply, GNS.timeGroup_apply, Z_translation R hz]

theorem Z_commute_heat (hz : z ∈ closed) (ht : 0 ≤ t) (x : GNS.space R) :
    Z R z ((timeHeat R).T t x) = (timeHeat R).T t (Z R z x) := by
  rw [← Z_heat R ht, Z_commute R hz (heat_closed ht), Z_heat R ht]

end StressTensor.IsingIII.RealTime.Tube
end
