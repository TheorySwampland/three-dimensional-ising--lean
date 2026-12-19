module

public import StressTensor.IsingIII.TTT.Wick.Clifford
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-! The standard Pauli matrices and their traces. Moving the first
generator through a product by anticommutation and closing the trace
gives the alternating pairing formulas over arbitrary real vectors. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation

/-- Two-component complex spin matrices. -/
abbrev SpinMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- The real-linear Pauli combination v₁σ₁ + v₂σ₂ + v₃σ₃. -/
def gamma (v : Point 2) : SpinMatrix :=
  !![(v 2 : ℂ), (v 0 : ℂ) - Complex.I * (v 1 : ℂ);
    (v 0 : ℂ) + Complex.I * (v 1 : ℂ), -(v 2 : ℂ)]

/-- The three Pauli matrices, numbered from zero. -/
def pauli (i : Index) : SpinMatrix := gamma (Pi.single i 1)

/-- Include the integer coefficients of a differentiated edge into real space. -/
def asPoint (v : Diag) : Point 2 := fun i => (v i : ℝ)

/-- Complex scalar formed from the Euclidean product of two real vectors. -/
def pairing (v w : Point 2) : ℂ := ((v ⬝ᵥ w : ℝ) : ℂ)

theorem gamma_smul (c : ℝ) (v : Point 2) :
    gamma (c • v) = (c : ℂ) • gamma v := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [gamma] <;> ring

theorem gamma_add (v w : Point 2) : gamma (v + w) = gamma v + gamma w := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [gamma] <;> ring

theorem gamma_anticommute (v w : Point 2) :
    gamma v * gamma w + gamma w * gamma v = (2 * pairing v w) • (1 : SpinMatrix) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [gamma, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, pairing,
      dotProduct, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im] <;> ring

theorem gamma_trace_two (v w : Point 2) :
    trace (gamma v * gamma w) = 2 * pairing v w := by
  have h := congrArg Matrix.trace (gamma_anticommute v w)
  rw [trace_add, trace_mul_comm (gamma w), trace_smul, trace_one, smul_eq_mul,
    Fintype.card_fin, Nat.cast_ofNat] at h
  linear_combination h / 2

private theorem exchange (v w : Point 2) :
    gamma v * gamma w = (2 * pairing v w) • (1 : SpinMatrix) - gamma w * gamma v :=
  eq_sub_iff_add_eq.mpr (gamma_anticommute v w)

private theorem slide (v w : Point 2) (M : SpinMatrix) :
    gamma v * (gamma w * M) =
      (2 * pairing v w) • M - gamma w * (gamma v * M) := by
  rw [← Matrix.mul_assoc, exchange, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc]

theorem gamma_trace_four (a b c d : Point 2) :
    trace (gamma a * (gamma b * (gamma c * gamma d))) =
      2 * (pairing a b * pairing c d - pairing a c * pairing b d + pairing a d * pairing b c) := by
  have h := trace_mul_comm (gamma a) (gamma b * (gamma c * gamma d))
  rw [slide a b, slide a c, exchange a d] at h
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc,
    Matrix.trace_sub, trace_smul, smul_eq_mul, gamma_trace_two] at h
  rw [trace_mul_comm (gamma a)]
  simp only [Matrix.mul_assoc]
  linear_combination -h / 2

theorem gamma_trace_six (a b c d e f : Point 2) :
    trace (gamma a * (gamma b * (gamma c * (gamma d * (gamma e * gamma f))))) =
      2 * (pairing a b * (pairing c d * pairing e f - pairing c e * pairing d f +
          pairing c f * pairing d e) -
        pairing a c * (pairing b d * pairing e f - pairing b e * pairing d f +
          pairing b f * pairing d e) +
        pairing a d * (pairing b c * pairing e f - pairing b e * pairing c f +
          pairing b f * pairing c e) -
        pairing a e * (pairing b c * pairing d f - pairing b d * pairing c f +
          pairing b f * pairing c d) +
        pairing a f * (pairing b c * pairing d e - pairing b d * pairing c e +
          pairing b e * pairing c d)) := by
  have h := trace_mul_comm (gamma a) (gamma b * (gamma c * (gamma d * (gamma e * gamma f))))
  rw [slide a b, slide a c, slide a d, slide a e, exchange a f] at h
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc,
    Matrix.trace_sub, trace_smul, smul_eq_mul, gamma_trace_four] at h
  rw [trace_mul_comm (gamma a)]
  simp only [Matrix.mul_assoc]
  linear_combination -h / 2

private theorem int_pair (v w : Diag) : pairing (asPoint v) (asPoint w) = (intDot v w : ℂ) := by
  simp [pairing, asPoint, dotProduct, intDot, Fin.sum_univ_succ]
  ring

private theorem basis_pair (i j : Index) :
    pairing (Pi.single i 1) (Pi.single j 1) = (kr i j : ℂ) := by
  simp only [pairing, single_dotProduct, one_mul, Pi.single_apply]
  by_cases h : i = j <;> simp [kr, h]

private theorem basis_left (i : Index) (w : Diag) :
    pairing (Pi.single i 1) (asPoint w) = (w i : ℂ) := by
  simp [pairing, asPoint, single_dotProduct]

private theorem basis_right (v : Diag) (j : Index) :
    pairing (asPoint v) (Pi.single j 1) = (v j : ℂ) := by
  simp [pairing, asPoint, dotProduct_single]

theorem trace4_eq (i : Index) (v : Diag) (j : Index) (w : Diag) :
    trace (pauli i * gamma (asPoint v) * pauli j * gamma (asPoint w)) =
      (trace4 i v j w : ℂ) := by
  simp only [pauli, Matrix.mul_assoc, gamma_trace_four, basis_pair, basis_left,
    basis_right, int_pair, trace4]
  push_cast
  rfl

theorem trace6_eq (i : Index) (v : Diag) (j : Index) (w : Diag) (k : Index) (z : Diag) :
    trace (pauli i * gamma (asPoint v) * pauli j * gamma (asPoint w) *
      pauli k * gamma (asPoint z)) = (trace6 i v j w k z : ℂ) := by
  simp only [pauli, Matrix.mul_assoc, gamma_trace_six, basis_pair, basis_left,
    basis_right, int_pair, trace6]
  push_cast
  rfl

end StressTensor.IsingIII.TTT.Wick
end
