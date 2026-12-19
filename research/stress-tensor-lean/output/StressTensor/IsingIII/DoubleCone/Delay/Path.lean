module

public import StressTensor.IsingIII.DoubleCone.Delay.Main
public import StressTensor.IsingIII.DoubleCone.ComplexChart.Main
public import StressTensor.IsingIII.RealTime.Kernel.Domain

/-! The exact direction of a complex displacement after the chart,
including the zero-height derivative. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Delay

open Matrix Filter Set QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open UniqueCFT.Diamond (time)
open UniqueCFT.Diamond.Domain (vertical vertical_im)
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Tube
open ComplexChart
open scoped Topology ContDiff

variable {n : ℕ} {K : Set (Point 2)} {c : Fin n → ℝ}

def shifted (x : Point 2) (u : ℝ) : PointC := realPoint x + Kernel.delay u

theorem shifted_apply (x : Point 2) (u : ℝ) :
    shifted x u = ![(x 0 : ℂ) + (u : ℂ) * Complex.I, (x 1 : ℂ), (x 2 : ℂ)] := by
  funext i
  fin_cases i <;> simp [shifted, realPoint, Kernel.delay, timeAxis, ray, time, vertical]

theorem shifted_zero (x : Point 2) : shifted x 0 = realPoint x := by
  rw [shifted, Kernel.delay_zero, add_zero]

theorem shifted_re (x : Point 2) (u : ℝ) : (dC (shifted x u)).re = d x + u ^ 2 := by
  norm_num [dC, shifted_apply, d, pow_two]
  ring

theorem shifted_im (x : Point 2) (u : ℝ) : (dC (shifted x u)).im = -(2 * x 0 * u) := by
  norm_num [dC, shifted_apply, pow_two]
  ring

theorem shifted_pos {x : Point 2} (hx : x ∈ cone) (u : ℝ) :
    0 < (dC (shifted x u)).re := by
  rw [shifted_re]
  exact add_pos_of_pos_of_nonneg (d_pos hx) (sq_nonneg _)

theorem shifted_ne {x : Point 2} (hx : x ∈ cone) (u : ℝ) :
    dC (shifted x u) ≠ 0 := fun he =>
  (shifted_pos hx u).ne' (congrArg Complex.re he)

def denom (x : Point 2) (u : ℝ) := (d x + u ^ 2) ^ 2 + (2 * x 0 * u) ^ 2

theorem normSq_dC (x : Point 2) (u : ℝ) : Complex.normSq (dC (shifted x u)) = denom x u := by
  rw [Complex.normSq_apply, shifted_re, shifted_im, denom]
  ring

/-- Smooth desingularization of the imaginary part divided by the
vertical increment. It is defined also when that increment is zero. -/
def velocity (x : Point 2) (u : ℝ) : Point 2 :=
  ![2 * (d x + u ^ 2 + 2 * x 0 ^ 2) / denom x u, 4 * x 0 * (1 - x 1) / denom x u,
    4 * x 0 * x 2 / denom x u]

theorem velocity_eq (x : Point 2) (u : ℝ) :
    imagPart (gC (shifted x u)) = u • velocity x u := by
  funext i
  fin_cases i <;> simp [imagPart, gC, velocity, Complex.div_im, normSq_dC, shifted_re, shifted_im] <;>
    rw [shifted_apply] <;> norm_num [d, pow_two] <;> ring

theorem velocity_zero {x : Point 2} (hx : x ∈ cone) : velocity x 0 = D x := by
  have hd := d_pos hx
  have ht : (![1, 0, 0] : Point 2) = Pi.single 0 1 := by
    funext i
    fin_cases i <;> simp
  rw [D, ht, mulVec_single_one]
  funext i
  fin_cases i <;> norm_num [velocity, denom, scale, L] <;>
    field_simp <;> ring

theorem velocity_continuous {x : Point 2} (hx : x ∈ cone) (u : ℝ) :
    ContinuousAt (fun p : Point 2 × ℝ => velocity p.1 p.2) (x, u) := by
  have hn : denom x u ≠ 0 := by
    rw [← normSq_dC]
    exact (Complex.normSq_pos.mpr (shifted_ne hx u)).ne'
  have hd : ContinuousAt (fun p : Point 2 × ℝ => denom p.1 p.2) (x,u) := by
    unfold denom d
    fun_prop
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [velocity] <;> refine ContinuousAt.div ?_ hd hn <;> (try unfold d) <;> fun_prop

#check @shifted_apply
#print axioms shifted_apply
#check @shifted_re
#print axioms shifted_re
#check @shifted_im
#print axioms shifted_im
#check @shifted_pos
#print axioms shifted_pos
#check @shifted_ne
#print axioms shifted_ne
#check @normSq_dC
#print axioms normSq_dC
#check @velocity_eq
#print axioms velocity_eq
#check @velocity_zero
#print axioms velocity_zero
#check @velocity_continuous
#print axioms velocity_continuous

end StressTensor.IsingIII.DoubleCone.Delay
end
