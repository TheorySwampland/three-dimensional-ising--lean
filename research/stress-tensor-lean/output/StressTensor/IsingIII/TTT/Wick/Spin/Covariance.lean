module

public import StressTensor.IsingIII.TTT.Wick.Spin.Transform
public import StressTensor.IsingIII.TTT.Wick.Spin.Similarity

/-! Separated similarity and inversion laws for the Majorana Wick contractions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open UniqueCFT Filter
open scoped Topology

/-- Each affine edge contributes the reciprocal of τ times the inverse
square scale. Under inversion the three negative edge signs cancel the
three negative vertex signs, separately in each cyclic order. -/
theorem covariant : Covariant majoranaPair majoranaTriple := by
  constructor
  · intro n r hr v
    have hd := regular_affine n r
    have hτ := tau_ne n
    constructor
    · intro x y hxy A B
      refine (pair_transform hd hd (line_affine n hr v hxy) (line_affine n hr v hxy.symm)
        A B).trans ?_
      simp only [affine]
      field_simp
    · intro x y z hxy hxz hyz A B C
      refine (triple_transform hd hd hd
        (line_affine n hr v hxy) (line_affine n hr v hyz) (line_affine n hr v hxz.symm)
        (line_affine n hr v hxz) (line_affine n hr v hyz.symm) (line_affine n hr v hxy.symm)
        A B C).trans ?_
      simp only [affine]
      field_simp
  · intro x y z hxy hxz hyz hx hy hz A B C
    refine (triple_transform (regular_kelvin x hx) (regular_kelvin y hy) (regular_kelvin z hz)
      (line_kelvin hx hy hxy) (line_kelvin hy hz hyz) (line_kelvin hz hx hxz.symm)
      (line_kelvin hx hz hxz) (line_kelvin hz hy hyz.symm) (line_kelvin hy hx hxy.symm)
      A B C).trans ?_
    simp only [kelvin]
    ring

end StressTensor.IsingIII.TTT.Wick.Spin
end
