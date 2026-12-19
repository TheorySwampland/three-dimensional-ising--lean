module

public import StressTensor.TwoPoint.Geometry

/-! The scalar, vector and transverse trace-free parts of a polarization in
a frame with third axis longitudinal. Off-diagonal entries of an arbitrary
test are symmetrized before taking components. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- The transverse vector is `(x,y)` and the transverse trace-free block
is `!![p,q; q,-p]`. -/
structure Polar where
  a : ℝ
  x : ℝ
  y : ℝ
  p : ℝ
  q : ℝ

def Polar.tensor (A : Polar) : Tensor :=
  !![A.p - A.a / 2, A.q, A.x; A.q, -A.p - A.a / 2, A.y; A.x, A.y, A.a]

def polar (A : Tensor) : Polar :=
  ⟨A 2 2 - A.trace / 3, (A 0 2 + A 2 0) / 2, (A 1 2 + A 2 1) / 2,
    (A 0 0 - A 1 1) / 2, (A 0 1 + A 1 0) / 2⟩

theorem Polar.symmetric (A : Polar) : A.tensor.IsSymm := by
  change A.tensor.transpose = A.tensor
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem Polar.traceless (A : Polar) : A.tensor.trace = 0 := by
  norm_num [tensor, Matrix.trace, Fin.sum_univ_three]
  ring

@[simp] theorem polar_tensor (A : Polar) : polar A.tensor = A := by
  rw [polar, Polar.traceless]
  cases A
  congr 1 <;> norm_num [Polar.tensor]

theorem tensor_polar (A : Tensor) :
    (polar A).tensor = (1 / 2 : ℝ) • (A + A.transpose) - (A.trace / 3) • (1 : Tensor) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Polar.tensor, polar, Matrix.trace, Fin.sum_univ_three, Matrix.one_apply] <;> ring

theorem tensor_polar_of_symm {A : Tensor} (hs : A.IsSymm) (ht : A.trace = 0) :
    (polar A).tensor = A := by
  rw [tensor_polar, hs.eq, ht, zero_div, zero_smul, sub_zero, ← two_smul ℝ A, smul_smul]
  norm_num

/-- Reflection of the longitudinal axis reverses the vector part alone. -/
def Polar.flip (A : Polar) : Polar := ⟨A.a, -A.x, -A.y, A.p, A.q⟩

def Polar.dot (A B : Polar) : ℝ := A.x * B.x + A.y * B.y

def Polar.pair (A B : Polar) : ℝ := 2 * (A.p * B.p + A.q * B.q)

def Polar.sandwich (A B C : Polar) : ℝ :=
  A.p * (B.x * C.x - B.y * C.y) + A.q * (B.x * C.y + B.y * C.x)

theorem Polar.contract_tensor (A B : Polar) :
    contract A.tensor B.tensor = 3 / 2 * A.a * B.a + 2 * A.dot B + A.pair B := by
  norm_num [contract, Fin.sum_univ_three, tensor, dot, pair]
  ring

/-- Four contractions in the axial frame. The classification theorem derives
this expression from the kernel symmetries. -/
def form (α β γ δ : ℝ) (A B C : Polar) : ℝ :=
  α * A.a * B.a * C.a +
    β * (A.a * B.dot C + B.a * C.dot A + C.a * A.dot B) +
    γ * (A.a * B.pair C + B.a * C.pair A + C.a * A.pair B) +
    δ * (A.sandwich B C + B.sandwich C A + C.sandwich A B)

theorem form_flip (α β γ δ : ℝ) (A B C : Polar) :
    form α β γ δ A.flip B.flip C = form α β γ δ A B C.flip := by
  simp only [form, Polar.flip, Polar.dot, Polar.pair, Polar.sandwich]
  ring

end StressTensor.IsingIII.TTT
end
