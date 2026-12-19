module

public import StressTensor.IsingIII.TTT.Wick.Loop
public import StressTensor.IsingIII.TTT.Wick.Cycle
public import StressTensor.IsingIII.TTT.Wick.LineEdge

/-! In the two-component Majorana normalization each closed Dirac
cycle has half weight. The sign is the Grassmann permutation sign,
and the three-vertex trace includes both orientations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

/-- The matrix propagator is minus the Pauli gradient of the scalar one. -/
def spinorPropagator (x y : Point 2) : SpinMatrix :=
  gamma (fun i => -propagator [i] x y)

theorem spinor_propagator {x y : Point 2} (h : x ≠ y) :
    spinorPropagator x y =
      ((1 / (4 * Real.pi * radius (x - y) ^ 3) : ℝ) : ℂ) • gamma (x - y) := by
  rw [spinorPropagator, ← gamma_smul]
  congr 1
  funext i
  rw [propagator, jet_one (sub_ne_zero.mpr h), Pi.smul_apply, smul_eq_mul]
  ring

theorem trace_four_real (a b c d : Point 2) :
    (gamma a * gamma b * gamma c * gamma d).trace.im = 0 := by
  simp only [Matrix.mul_assoc, gamma_trace_four, pairing]
  simp

theorem trace_six_real (a b c d e f : Point 2) :
    (gamma a * gamma b * gamma c * gamma d * gamma e * gamma f).trace.im = 0 := by
  simp only [Matrix.mul_assoc, gamma_trace_six, pairing]
  simp

/-- Follow a Wick permutation from vertex zero. -/
def oriented (x y z : Point 2) (A B C : Tensor) (σ : FermiCycle 3) : ℝ :=
  let i := σ.val 0
  let j := σ.val i
  diracTriangle x (![x,y,z] i) (![x,y,z] j) A (![A,B,C] i) (![A,B,C] j)

theorem oriented_eq (x y z : Point 2) (A B C : Tensor) (σ : FermiCycle 3) :
    oriented x y z A B C σ =
      if σ.val 0 = 1 then diracTriangle x y z A B C else diracTriangle x z y A C B := by
  rcases cycle_three_order σ with ⟨h₀, h₁, _⟩ | ⟨h₀, _, h₂⟩
  · simp only [oriented, h₀, h₁, ite_true]
    rfl
  · simp only [oriented, h₀, h₂, ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    rfl

def majoranaTT (x y : Point 2) (A B : Tensor) : ℝ :=
  (1 / 2) * ∑ σ : FermiCycle 2, loopSign σ *
    diracDouble x (![x, y] (σ.val 0)) A (![A, B] (σ.val 0))

def majoranaTTT (x y z : Point 2) (A B C : Tensor) : ℝ :=
  (1 / 2) * ∑ σ : FermiCycle 3, loopSign σ * oriented x y z A B C σ

theorem majoranaTT_eq (x y : Point 2) (A B : Tensor) :
    majoranaTT x y A B = -(1 / 2) * diracDouble x y A B := by
  simp only [majoranaTT, (fun σ => (cycle_two_order σ).1), cons_val_one, cons_val_zero, cycle_two]
  ring

theorem majoranaTTT_eq (x y z : Point 2) (A B C : Tensor) :
    majoranaTTT x y z A B C =
      -(1 / 2) * (diracTriangle x y z A B C + diracTriangle x z y A C B) := by
  simp only [majoranaTTT, oriented_eq, cycle_three]
  ring

end StressTensor.IsingIII.TTT.Wick
end
