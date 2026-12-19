module

public import StressTensor.IsingIII.TTT.Wick.Full

/-! Covariance statements for two- and three-leg stress readings.
These interfaces do not assert any field axioms. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

open UniqueCFT

abbrev Two := Point 2 → Point 2 → Tensor → Tensor → ℝ
abbrev Three := Point 2 → Point 2 → Point 2 → Tensor → Tensor → Tensor → ℝ

def PairMotion (F : Two) (Q : Tensor) (r : ℝ) (v : Point 2) : Prop :=
  ∀ {x y : Point 2}, x ≠ y → ∀ A B : Tensor,
    F (r • Q.mulVec x + v) (r • Q.mulVec y + v) (transform Q A) (transform Q B) =
      F x y A B / r ^ 6

def TripleMotion (F : Three) (Q : Tensor) (r : ℝ) (v : Point 2) : Prop :=
  ∀ {x y z : Point 2}, x ≠ y → x ≠ z → y ≠ z → ∀ A B C : Tensor,
    F (r • Q.mulVec x + v) (r • Q.mulVec y + v) (r • Q.mulVec z + v)
      (transform Q A) (transform Q B) (transform Q C) = F x y z A B C / r ^ 9

def Inverts (F : Three) : Prop :=
  ∀ {x y z : Point 2}, x ≠ y → x ≠ z → y ≠ z → x ≠ 0 → y ≠ 0 → z ≠ 0 →
    ∀ A B C : Tensor, F (Kelvin.inv x) (Kelvin.inv y) (Kelvin.inv z)
      (transform (inversionMatrix x) A) (transform (inversionMatrix y) B)
      (transform (inversionMatrix z) C) =
        radius x ^ 6 * radius y ^ 6 * radius z ^ 6 * F x y z A B C

/-- Only a single plane reflection, translation and dilation are needed
at a time. A zero normal represents the identity. -/
def Covariant (F : Two) (G : Three) : Prop :=
  (∀ (n : Point 2) {r : ℝ}, 0 < r → ∀ v : Point 2,
    PairMotion F (inversionMatrix n) r v ∧ TripleMotion G (inversionMatrix n) r v) ∧
    Inverts G

def PairAxis (F : Two) : Prop :=
  ∀ A B : Tensor, F 0 pole A B =
    (3 / (2 * (4 * Real.pi) ^ 2)) * contract (project A) (transform (inversionMatrix pole) (project B))

def TripleAxis (F : Three) (p q : ℝ) : Prop :=
  ∀ A B C : Tensor, 8 * (4 * Real.pi) ^ 3 * F (-pole) 0 pole A B C = evaluate p q A B C

end StressTensor.IsingIII.TTT.Wick
end
