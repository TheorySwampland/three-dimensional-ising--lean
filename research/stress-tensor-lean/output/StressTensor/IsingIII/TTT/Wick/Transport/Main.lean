module

public import StressTensor.IsingIII.TTT.Wick.Transport.Chart
public import StressTensor.IsingIII.TTT.BasisKernel.Kernel

/-! Transport of the two- and three-point Wick readings from the axis
to arbitrary separated configurations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open StressTensor.TwoPoint

/-- Every separated ordered triple is reached from the axial reading by
finite conformal transformations, with no restriction on the tests. -/
theorem transport_triple {F : Two} {G : Three} (h : Covariant F G)
    {p q : ℝ} (ha : TripleAxis G p q) (x y z : Point 2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (A B C : Tensor) :
    BasisKernel.kernel p q ![x, y, z] ![A, B, C] = G x y z A B C := by
  have hx := sub_ne_zero.mpr hxz
  have hy := sub_ne_zero.mpr hyz
  have hne : x - z ≠ y - z := sub_left_inj.not.mpr hxy
  have he := Agrees.chart_pair h ha (inv_ne hx) (inv_ne hy) (Kelvin.inv_bijective.1.ne hne)
  rw [Kelvin.inv_inv, Kelvin.inv_inv] at he
  have ht := he.translate h hne hx hy z
  rw [sub_add_cancel, sub_add_cancel, zero_add] at ht
  exact ht A B C

end StressTensor.IsingIII.TTT.Wick
end
