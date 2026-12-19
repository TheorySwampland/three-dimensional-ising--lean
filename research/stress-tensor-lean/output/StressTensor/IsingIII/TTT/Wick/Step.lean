module

public import StressTensor.IsingIII.TTT.Wick.Green

/-! A signed axial step contributes its sign to the unit normal.
The integer edge weights absorb the radial denominator up to order four. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {s : ℤ} {w : Word}

theorem step_ne (hs : IsStep s) : (s : ℝ) • pole ≠ 0 := by
  apply smul_ne_zero _ pole_ne
  rcases hs with rfl | rfl | rfl | rfl <;> norm_num

theorem step_radius (s : ℤ) : radius ((s : ℝ) • pole) = |(s : ℝ)| := by
  norm_num [radius, pole, Fin.sum_univ_three, Pi.single_apply, Real.sqrt_sq_eq_abs]

theorem step_normal (hs : IsStep s) (i : Index) :
    ((s : ℝ) • pole) i / radius ((s : ℝ) • pole) = (normal s i : ℝ) := by
  rw [step_radius, Pi.smul_apply, smul_eq_mul, pole, Pi.single_apply, normal]
  by_cases hi : i = 2
  · rcases hs with rfl | rfl | rfl | rfl <;> norm_num [hi]
  · simp [hi]

/-- At the four allowed displacements, 32 clears the scalar radial
denominator without changing the angular factor. -/
theorem edgeJet_div (hs : IsStep s) (hw : w.length ≤ 4) :
    (edgeJet s w : ℝ) / 32 = (unitJet s w : ℝ) / radius ((s : ℝ) • pole) ^ (w.length + 1) := by
  rw [edgeJet, Int.cast_mul, step_radius]
  rcases hs with rfl | rfl | rfl | rfl <;> norm_num
  all_goals
    have hn : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 ∨ w.length = 3 ∨ w.length = 4 := by omega
    rcases hn with hn | hn | hn | hn | hn <;> rw [hn] <;> norm_num <;> ring

end StressTensor.IsingIII.TTT.Wick
end
