module

public import StressTensor.IsingIII.TTT.Wick.Green
import UniqueCFT.Analysis.Newton
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Directional differentiation of homogeneous functions and the first two
jets of the inverse Euclidean radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open scoped Topology ContDiff

variable {x : Point 2}

/-- All iterated partial derivatives of the propagator are smooth away
from the coincidence point. -/
theorem jet_smooth (hx : x ≠ 0) (w : Word) : ContDiffAt ℝ ∞ (jet w) x := by
  induction w with
  | nil =>
    change ContDiffAt ℝ ∞ (fun p => (radius p)⁻¹) x
    simpa only [sub_zero, one_div] using contDiffAt_newton 1 hx
  | cons i w ih =>
    change ContDiffAt ℝ ∞ (fun p => fderiv ℝ (jet w) p (Pi.single i 1)) x
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem jet_diff (hx : x ≠ 0) (w : Word) (_hw : w.length ≤ 3) :
    DifferentiableAt ℝ (jet w) x :=
  (jet_smooth hx w).differentiableAt (by simp)

def shift (x : Point 2) (i : Index) (t : ℝ) : Point 2 := x + t • Pi.single i 1

@[simp] theorem shift_zero (x : Point 2) (i : Index) : shift x i 0 = x := by simp [shift]

theorem shift_deriv (x : Point 2) (i : Index) :
    HasDerivAt (shift x i) (Pi.single i 1) 0 := by
  have he := ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i 1 : Point 2)).const_add x
  rw [one_smul] at he
  exact he

theorem radius_deriv (hx : x ≠ 0) (i : Index) :
    HasDerivAt (fun t => radius (shift x i t)) (x i / radius x) 0 := by
  have hr : ContDiffAt ℝ ∞ radius (shift x i 0) := by
    simpa only [shift_zero, sub_zero] using contDiffAt_radius_sub hx
  have he := (hr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (shift_deriv x i)
  apply he.congr_deriv
  simpa only [shift_zero, sub_zero, Pi.zero_apply] using partial_radius_sub hx i

theorem direction_deriv (hx : x ≠ 0) (i j : Index) :
    HasDerivAt (fun t => shift x i t j / radius (shift x i t))
      (((kr i j : ℝ) - (x i / radius x) * (x j / radius x)) / radius x) 0 := by
  have hd : HasDerivAt (fun t => shift x i t j) (kr i j : ℝ) 0 := by
    have he := ((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single i 1 : Point 2) j)).const_add (x j)
    simpa [shift, Pi.single_apply, kr, eq_comm] using he
  have hp := (radius_pos_of_ne _ hx).ne'
  apply (hd.fun_div (radius_deriv hx i) (by rw [shift_zero]; exact hp)).congr_deriv
  rw [shift_zero]
  field_simp

/-- An expression valid on punctured space can be differentiated along
a coordinate line through any nonzero point. -/
theorem next_jet (hx : x ≠ 0) (i : Index) (w : Word) {f : Point 2 → ℝ}
    (hf : ∀ y, y ≠ 0 → jet w y = f y) :
    HasDerivAt (fun t => f (shift x i t)) (jet (i :: w) x) 0 := by
  have hw := (jet_smooth (x := shift x i 0) (by rwa [shift_zero]) w).differentiableAt (by simp)
  have he := hw.hasFDerivAt.comp_hasDerivAt 0 (shift_deriv x i)
  rw [shift_zero] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [(shift_deriv x i).continuousAt.eventually_ne
    (show shift x i 0 ≠ 0 by rwa [shift_zero])] with t ht
  exact (hf _ ht).symm

theorem jet_one (hx : x ≠ 0) (i : Index) :
    jet [i] x = -(x i / radius x) / radius x ^ 2 := by
  have he := partial_newton 1 hx i
  simp only [sub_zero, Pi.zero_apply, one_div] at he
  change fderiv ℝ (fun p => (radius p)⁻¹) x (Pi.single i 1) = _
  rw [he]
  have hp := (radius_pos_of_ne _ hx).ne'
  field_simp

theorem jet_two (hx : x ≠ 0) (i j : Index) :
    jet [i, j] x =
      (3 * (x i / radius x) * (x j / radius x) - (kr i j : ℝ)) / radius x ^ 3 := by
  have he := next_jet hx i [j] (fun _ hy => jet_one hy j)
  have hp := (radius_pos_of_ne _ hx).ne'
  have hd := (direction_deriv hx i j).fun_neg.fun_div ((radius_deriv hx i).fun_pow 2)
    (by rw [shift_zero]; exact pow_ne_zero _ hp)
  rw [he.unique hd, shift_zero]
  norm_num
  field_simp
  ring

end StressTensor.IsingIII.TTT.Wick
end
