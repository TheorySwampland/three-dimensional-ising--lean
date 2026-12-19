module

public import StressTensor.IsingIII.TTT.Wick.Axis.SpinVertex

/-! Actual Pauli edge traces at nonzero axial steps. Each incoming
sign from a stress vertex is paired with its own arrival edge. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

private theorem legSign_complex (m : Bool) :
    (if m then (1 : ℂ) else -1) = ((legSign m : ℝ) : ℂ) := by
  cases m <;> norm_num [legSign]

private theorem trace_pair (a b : Entry) (m n : Bool) :
    1 * legSign m * legSign n *
      (pauli a.1 * spinEdge 0 pole (fermionOut a.2.1 m) (fermionIn b.2.1 n) *
        pauli b.1 * spinEdge pole 0 (fermionOut b.2.1 n) (fermionIn a.2.1 m)).trace.re =
      (trace4 a.1 (fermionEdge (-1) a.2.1 m b.2.1 n)
        b.1 (fermionEdge 1 b.2.1 n a.2.1 m) : ℝ) / (32 * (4 * Real.pi)) ^ 2 := by
  have he :
      (pauli a.1 * gamma (spinVector 0 pole a.2.1 m b.2.1 n) *
        pauli b.1 * gamma (spinVector pole 0 b.2.1 n a.2.1 m)).trace.re =
        (trace4 a.1 (fermionEdge (-1) a.2.1 m b.2.1 n)
          b.1 (fermionEdge 1 b.2.1 n a.2.1 m) : ℝ) / (32 * (4 * Real.pi)) ^ 2 := by
    rw [spin_edge neg_one_step short_edge, spin_edge one_step short_back]
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, trace4_eq,
      ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [← he]
  simp only [spinVector_edge, legSign_complex, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

private theorem trace_triangle {s t u : ℤ} {x y z : Point 2}
    (hs : IsStep s) (ht : IsStep t) (hu : IsStep u) (hxy : x - y = (s : ℝ) • pole)
    (hyz : y - z = (t : ℝ) • pole) (hzx : z - x = (u : ℝ) • pole)
    (a b c : Entry) (m n l : Bool) :
    1 * legSign m * legSign n * legSign l *
      (pauli a.1 * spinEdge x y (fermionOut a.2.1 m) (fermionIn b.2.1 n) *
        pauli b.1 * spinEdge y z (fermionOut b.2.1 n) (fermionIn c.2.1 l) *
        pauli c.1 * spinEdge z x (fermionOut c.2.1 l) (fermionIn a.2.1 m)).trace.re =
      (trace6 a.1 (fermionEdge s a.2.1 m b.2.1 n)
        b.1 (fermionEdge t b.2.1 n c.2.1 l)
        c.1 (fermionEdge u c.2.1 l a.2.1 m) : ℝ) / (32 * (4 * Real.pi)) ^ 3 := by
  have he :
      (pauli a.1 * gamma (spinVector x y a.2.1 m b.2.1 n) *
        pauli b.1 * gamma (spinVector y z b.2.1 n c.2.1 l) *
        pauli c.1 * gamma (spinVector z x c.2.1 l a.2.1 m)).trace.re =
        (trace6 a.1 (fermionEdge s a.2.1 m b.2.1 n)
          b.1 (fermionEdge t b.2.1 n c.2.1 l)
          c.1 (fermionEdge u c.2.1 l a.2.1 m) : ℝ) / (32 * (4 * Real.pi)) ^ 3 := by
    rw [spin_edge hs hxy, spin_edge ht hyz, spin_edge hu hzx]
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, trace6_eq,
      ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [← he]
  simp only [spinVector_edge, legSign_complex, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

theorem spinPair_sum (i j : Fin 5) :
    majoranaPair 0 pole (basisTest i) (basisTest j) =
      -(1 / 2 : ℝ) * ((intSpinPair i j : ℝ) / (4 * (4 * (32 * (4 * Real.pi)) ^ 2))) := by
  rw [majoranaPair, intSpinPair]
  apply congrArg ((-(1 / 2 : ℝ)) * ·)
  rw [← one_mul (spinVertex _ _)]
  apply spinVertex_fold
  intro a m
  apply spinVertex_fold
  intro b n
  exact trace_pair a b m n

theorem spinLoop_sum {s t u : ℤ} {x y z : Point 2}
    (hs : IsStep s) (ht : IsStep t) (hu : IsStep u) (hxy : x - y = (s : ℝ) • pole)
    (hyz : y - z = (t : ℝ) • pole) (hzx : z - x = (u : ℝ) • pole)
    (i j k : Fin 5) :
    orientedTriple x y z (basisTest i) (basisTest j) (basisTest k) =
      (intSpinLoop s t u i j k : ℝ) / (4 * (4 * (4 * (32 * (4 * Real.pi)) ^ 3))) := by
  rw [orientedTriple, intSpinLoop, ← one_mul (spinVertex _ _)]
  apply spinVertex_fold
  intro a m
  apply spinVertex_fold
  intro b n
  apply spinVertex_fold
  intro c l
  exact trace_triangle hs ht hu hxy hyz hzx a b c m n l

theorem spinTriple_sum (i j k : Fin 5) :
    majoranaTriple (-pole) 0 pole (basisTest i) (basisTest j) (basisTest k) =
      -(1 / 2 : ℝ) * ((intSpinTriple i j k : ℝ) / (4 * (4 * (4 * (32 * (4 * Real.pi)) ^ 3)))) := by
  rw [majoranaTriple,
    spinLoop_sum neg_one_step neg_one_step two_step left_edge short_edge long_edge,
    spinLoop_sum neg_two_step one_step one_step long_back short_back left_back,
    intSpinTriple, Int.cast_add, add_div]

end StressTensor.IsingIII.TTT.Wick
end
