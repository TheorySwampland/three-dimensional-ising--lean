module

public import StressTensor.IsingIII.TTT.Wick.Line
public import StressTensor.IsingIII.TTT.Wick.Edge
public import StressTensor.IsingIII.TTT.Wick.Endpoint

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

/-- The normalized two-endpoint scalar line on any signed axial edge. -/
theorem scalarLine_eq (hs : IsStep s) {x y : Point 2} (he : x - y = (s : ℝ) • pole)
    (i m j n : Index) :
    scalarLine x y i m j n = (scalarEdge s i m j n : ℝ) / (32 * (4 * Real.pi)) := by
  have hxy : x ≠ y := sub_ne_zero.mp (by rw [he]; exact step_ne hs)
  rw [scalarLine, endpoint_scalar hxy]
  exact scalar_jet_edge hs he i m j n

/-- The three Clifford components share the same scalar normalization. -/
theorem spinVector_eq (hs : IsStep s) {x y : Point 2} (he : x - y = (s : ℝ) • pole)
    (i : Index) (m : Bool) (j : Index) (n : Bool) :
    spinVector x y i m j n = (32 * (4 * Real.pi))⁻¹ •
      (fun r => (fermionEdge s i m j n r : ℝ) : Point 2) := by
  have hxy : x ≠ y := sub_ne_zero.mp (by rw [he]; exact step_ne hs)
  funext r
  rw [spinVector, endpoint_gamma hxy, Pi.smul_apply, smul_eq_mul]
  exact spin_jet_edge hs he i m j n r

end StressTensor.IsingIII.TTT.Wick
end
