module

public import StressTensor.IsingIII.TTT.Wick.Line
public import StressTensor.IsingIII.TTT.Wick.Edge

/-! On the four signed axial steps the actual Green derivatives give
the integer edge weights with one common normalization. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open QFTInfra.Foundation

variable {s : ℤ} {x y : Point 2}

/-- The arrival sign multiplies the normalized scalar jet. -/
theorem scalar_jet_edge (hs : IsStep s) (he : x - y = (s : ℝ) • pole)
    (i m j n : Index) :
    (-1 : ℝ) ^ (scalarIn j n).length * jet (scalarOut i m ++ scalarIn j n) (x - y) /
      (4 * Real.pi) = (scalarEdge s i m j n : ℝ) / (32 * (4 * Real.pi)) := by
  have hw : (scalarOut i m ++ scalarIn j n).length ≤ 4 := by
    fin_cases m <;> fin_cases n <;> norm_num [scalarOut, scalarIn]
  rw [he, jet_edge hs hw, scalarEdge, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

/-- The incoming vertex sign cancels the sign from differentiating
at the arrival endpoint. -/
theorem spin_jet_edge (hs : IsStep s) (he : x - y = (s : ℝ) • pole)
    (i : Index) (m : Bool) (j : Index) (n : Bool) (r : Index) :
    (if n then (1 : ℝ) else -1) * -((-1 : ℝ) ^ (fermionIn j n).length *
      jet (r :: (fermionOut i m ++ fermionIn j n)) (x - y) / (4 * Real.pi)) =
      (32 * (4 * Real.pi))⁻¹ * (fermionEdge s i m j n r : ℝ) := by
  have hw : (r :: (fermionOut i m ++ fermionIn j n)).length ≤ 4 := by
    cases m <;> cases n <;> norm_num [fermionOut, fermionIn]
  rw [he, jet_edge hs hw, fermionEdge, Int.cast_neg]
  cases n <;> norm_num [fermionIn] <;> ring

end StressTensor.IsingIII.TTT.Wick
end
