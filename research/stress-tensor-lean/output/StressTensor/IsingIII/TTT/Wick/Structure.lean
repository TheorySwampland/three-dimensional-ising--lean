module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Definition
import StressTensor.IsingIII.TTT.Wick.Identification

/-! The separated Wick contractions give the two normalized stress
structures. The common two-point coefficient is derived with the same
propagators as the two three-point readings. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

open QFTInfra.Foundation
open StressTensor.IsingIII.TTT.BasisKernel
open StressTensor.IsingIII.TTT.Wick (scalar_pair scalar_triple majorana_pair majorana_triple)

/-- The improved real scalar with Green function 1/(4πr). -/
theorem scalar_stress_structure :
    (∀ (x y : Point 2), x ≠ y → ∀ A B : Tensor,
      scalarPair x y A B =
        (3 / (2 * (4 * Real.pi) ^ 2)) / radius (x - y) ^ 6 *
          contract (project A) (transform (inversionMatrix (x - y)) (project B))) ∧
    ∃ K : Kernel, IsAdmissible K ∧
      axial K longitudinal longitudinal longitudinal = -675 / 32 ∧
      axial K transverse longitudinal transverse = -126 / 32 ∧
      ∀ x y z : Point 2, x ≠ y → x ≠ z → y ≠ z → ∀ A B C : Tensor,
        K ![x, y, z] ![A, B, C] = scalarTriple x y z A B C := by
  obtain ⟨hn, hw⟩ := readings (-675 / 32) (-126 / 32)
  exact ⟨scalar_pair, scalarKernel, scalar_admissible, hn, hw, scalar_triple⟩

/-- The two-component Majorana field with one half of the fermion loop. -/
theorem majorana_stress_structure :
    (∀ (x y : Point 2), x ≠ y → ∀ A B : Tensor,
      majoranaPair x y A B =
        (3 / (2 * (4 * Real.pi) ^ 2)) / radius (x - y) ^ 6 *
          contract (project A) (transform (inversionMatrix (x - y)) (project B))) ∧
    ∃ K : Kernel, IsAdmissible K ∧
      axial K longitudinal longitudinal longitudinal = -540 / 32 ∧
      axial K transverse longitudinal transverse = -144 / 32 ∧
      ∀ x y z : Point 2, x ≠ y → x ≠ z → y ≠ z → ∀ A B C : Tensor,
        K ![x, y, z] ![A, B, C] = majoranaTriple x y z A B C := by
  obtain ⟨hn, hw⟩ := readings (-540 / 32) (-144 / 32)
  exact ⟨majorana_pair, majoranaKernel, majorana_admissible, hn, hw, majorana_triple⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
