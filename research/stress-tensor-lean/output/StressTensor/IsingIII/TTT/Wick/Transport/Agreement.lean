module

public import StressTensor.IsingIII.TTT.Wick.Transport.Pair
import StressTensor.IsingIII.TTT.BasisKernel.Primary
import StressTensor.IsingIII.TTT.BasisKernel.Axis

/-! Pointwise agreement for every test is preserved by one reflection,
dilation or translation and by inversion away from its pole. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open StressTensor.TwoPoint

variable {F : Two} {G : Three} {p q r : ℝ} {x y z : Point 2}

/-- All polarizations agree at these positions. -/
def Agrees (G : Three) (p q : ℝ) (x y z : Point 2) : Prop :=
  ∀ A B C : Tensor, BasisKernel.value p q x y z A B C = G x y z A B C

theorem Agrees.axis (ha : TripleAxis G p q) : Agrees G p q (-pole) 0 pole := by
  intro A B C
  exact mul_left_cancel₀ (by positivity)
    ((BasisKernel.value_axis p q A B C).trans (ha A B C).symm)

theorem Agrees.motion (he : Agrees G p q x y z) (h : Covariant F G)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (n : Point 2) (hr : 0 < r) (v : Point 2) :
    Agrees G p q (r • (inversionMatrix n).mulVec x + v)
      (r • (inversionMatrix n).mulVec y + v) (r • (inversionMatrix n).mulVec z + v) := by
  intro A B C
  have hs := BasisKernel.value_similarity p q hxy hxz hyz
    (transform (inversionMatrix n) A) (transform (inversionMatrix n) B)
    (transform (inversionMatrix n) C) (mirror_orthogonal n) hr v
  have hg := (h.1 n hr v).2 hxy hxz hyz (transform (inversionMatrix n) A)
    (transform (inversionMatrix n) B) (transform (inversionMatrix n) C)
  simp only [mirror_cancel] at hs hg
  rw [hs, hg, he, Real.rpow_neg hr.le, div_eq_mul_inv, mul_comm]
  norm_num

theorem Agrees.translate (he : Agrees G p q x y z) (h : Covariant F G)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (v : Point 2) :
    Agrees G p q (x + v) (y + v) (z + v) := by
  have hi : inversionMatrix 0 = 1 := by simp [inversionMatrix]
  simpa only [hi, one_mulVec, one_smul] using he.motion h hxy hxz hyz 0 zero_lt_one v

theorem Agrees.invert (he : Agrees G p q x y z) (h : Covariant F G)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    Agrees G p q (Kelvin.inv x) (Kelvin.inv y) (Kelvin.inv z) := by
  intro A B C
  have hs := BasisKernel.value_inversion p q hxy hxz hyz (transform (inversionMatrix x) A)
    (transform (inversionMatrix y) B) (transform (inversionMatrix z) C) hx hy hz
  have hg := h.2 hxy hxz hyz hx hy hz (transform (inversionMatrix x) A)
    (transform (inversionMatrix y) B) (transform (inversionMatrix z) C)
  simp only [mirror_cancel] at hs hg
  rw [hs, hg, he]

end StressTensor.IsingIII.TTT.Wick
end
