module

public import StressTensor.IsingIII.EvenPair.Window.Moment
public import UniqueCFT.Conformal.Magnetic.HeatProbe
import Mathlib.MeasureTheory.Group.Integral

/-! A plane point window and its positive-time profile may shrink
at independent rates. The base point includes both translations. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenPair.Window

open MeasureTheory Filter UniqueCFT QFTInfra.Foundation
open UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.GNS.Spectrum.Wick

#check @Plane.UnitTrial.test
#check @Plane.pointTrial_unit
#check @Plane.Profile.test_move
#check @GNS.shift_add
#check @GNS.shift_apply
#check @HeatField.scale_tendsto
#check @integral_sub_right_eq_self

theorem test_window (F : Plane.Profile) (X : Plane.Place) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      let f := GNS.shift (timeShiftVec 2 t) (F.test (Plane.moveTrial X (Plane.pointTrial n)) m)
      (∀ y, 0 ≤ f y) ∧ (∫ y, f y) = 1 ∧ ∀ y, f y ≠ 0 → dist y (Plane.join t X) ≤ r := by
  have he : timeShiftVec 2 t + Plane.join 0 X = Plane.join t X := by
    funext i
    cases i using Fin.cases <;> simp [timeShiftVec]
  filter_upwards [HeatField.scale_tendsto.eventually_le_const hr] with n hn
  filter_upwards [HeatField.scale_tendsto.eventually_le_const hr] with m hm
  have htest := (Plane.pointTrial_unit n).test F m
  have hs := congrFun (GNS.shift_add (timeShiftVec 2 t) (Plane.join 0 X))
    (F.test (Plane.pointTrial n) m)
  rw [he, Function.comp_apply] at hs
  simp only [F.test_move, ← hs, GNS.shift_apply]
  refine ⟨fun y => htest.nonneg _, ?_, fun y hy => ?_⟩
  · rw [integral_sub_right_eq_self]
    exact htest.mass
  · have h := Metric.mem_closedBall.mp (htest.support (Function.mem_support.mpr hy))
    rw [dist_zero_right] at h
    rw [dist_eq_norm]
    exact h.trans (max_le hn hm)

#check @test_window
#print axioms test_window

end StressTensor.IsingIII.EvenPair.Window
