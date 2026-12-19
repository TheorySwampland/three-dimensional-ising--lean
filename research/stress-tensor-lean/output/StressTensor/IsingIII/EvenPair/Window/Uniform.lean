module

public import StressTensor.IsingIII.EvenPair.Window.Main
import Mathlib.MeasureTheory.Group.Integral

/-! The same spatial cutoff works for every translated center. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenPair.Window

open MeasureTheory Filter UniqueCFT QFTInfra.Foundation
open UniqueCFT.Diamond.Domain.Magnetic
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.GNS.Spectrum.Wick

#check @test_window
#check @Plane.Profile.test_move
#check @GNS.shift_add

theorem test_uniform (F : Plane.Profile) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Plane.Place, ∀ᶠ m : ℕ in atTop,
      let f := GNS.shift (timeShiftVec 2 t) (F.test (Plane.moveTrial X (Plane.pointTrial n)) m)
      (∀ y, 0 ≤ f y) ∧ (∫ y, f y) = 1 ∧ ∀ y, f y ≠ 0 → dist y (Plane.join t X) ≤ r := by
  have h₀ : Plane.join 0 0 = 0 := by
    funext i
    cases i using Fin.cases <;> simp
  have ht : timeShiftVec 2 0 = 0 := by
    funext i
    simp [timeShiftVec]
  filter_upwards [test_window F 0 0 hr] with n hn
  intro X
  have hj : timeShiftVec 2 t + Plane.join 0 X = Plane.join t X := by
    funext i
    cases i using Fin.cases <;> simp [timeShiftVec]
  filter_upwards [hn] with m hm
  simp only [F.test_move, h₀, ht, GNS.shift_zero, id_eq] at hm
  have he := congrFun (GNS.shift_add (timeShiftVec 2 t) (Plane.join 0 X))
    (F.test (Plane.pointTrial n) m)
  rw [hj, Function.comp_apply] at he
  simp only [F.test_move, ← he, GNS.shift_apply]
  refine ⟨fun y => hm.1 _, ?_, fun y hy => ?_⟩
  · rw [integral_sub_right_eq_self]
    exact hm.2.1
  · have hd := hm.2.2 _ hy
    rw [dist_zero_right] at hd
    rwa [dist_eq_norm]

#check @test_uniform
#print axioms test_uniform

end StressTensor.IsingIII.EvenPair.Window
