module

public import StressTensor.IsingIII.Collision.Operator
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases

/-! The two placements are linear in the four blocks. Both act
identically on the real coordinate directions used by the null vector. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Pullback

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open EvenOrder (jet)
open scoped ContDiff Topology

private theorem reflect_add (x y : Point 2) :
    reflect (x + y) = reflect x + reflect y := by
  funext i
  fin_cases i <;> simp [reflect, add_comm]

private theorem reflect_smul (c : ℝ) (x : Point 2) :
    reflect (c • x) = c • reflect x := by
  funext i
  fin_cases i <;> simp [reflect]

/-- The two placements, including the reflected displacement, are linear
maps on the entire configuration space at fixed scale. -/
def placement (b : Bool) (t : ℝ) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := place b t
      map_add' := by
        intro x y
        funext j
        cases b <;> fin_cases j <;>
          simp [place, reflect_add, smul_add, add_add_add_comm, add_sub_add_comm]
      map_smul' := by
        intro c x
        funext j
        cases b <;> fin_cases j <;>
          simp [place, reflect_smul, smul_add, smul_sub, smul_comm t c] }

theorem placement_apply (b : Bool) (t : ℝ) (x : Space) : placement b t x = place b t x := rfl

private theorem reflect_axis {i : Fin 3} (hi : i ≠ 2) :
    reflect (Pi.single i 1) = Pi.single i 1 := by
  funext h
  fin_cases h <;> simp [reflect, Pi.single_apply, Ne.symm hi]

private theorem reflect_neg (x : Point 2) : reflect (-x) = -reflect x := by
  simpa using reflect_smul (-1) x

private theorem reflect_zero : reflect 0 = 0 := by
  funext i
  fin_cases i <;> simp [reflect]

/-- Apart from the third coordinate the two placements carry the same
derivative directions into the original magnetic slots. -/
theorem placement_direction (b : Bool) (t : ℝ) (j : Fin 4) {i : Fin 3} (hi : i ≠ 2) :
    placement b t (direction t j i) = (2 * t) • axis j i := by
  funext k
  fin_cases j <;> fin_cases k <;>
    simp [placement_apply, place, direction, axis, reflect_axis hi,
      reflect_neg, reflect_zero, mul_smul, two_smul]

end StressTensor.IsingIII.Collision.Pullback
end
