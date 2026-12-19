module

public import StressTensor.IsingIII.TTT.Wick.Full
public import StressTensor.IsingIII.TTT.Wick.Main
import StressTensor.IsingIII.TTT.Wick.Axis.Main
import StressTensor.IsingIII.TTT.Wick.Transport.Main
import StressTensor.IsingIII.TTT.Wick.Scalar.Covariance
import StressTensor.IsingIII.TTT.Wick.Spin.Covariance

/-! Separated Wick identification for arbitrary polarizations and its
consequence for the two Ward coordinates. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

open BasisKernel (scalarKernel majoranaKernel scalar_admissible majorana_admissible readings)

theorem scalar_pair (x y : Point 2) (hxy : x ≠ y) (A B : Tensor) :
    scalarPair x y A B = twoPointUnit / radius (x - y) ^ 6 *
      contract (project A) (transform (inversionMatrix (x - y)) (project B)) :=
  transport_pair Scalar.covariant scalar_pair_axis x y hxy A B

theorem majorana_pair (x y : Point 2) (hxy : x ≠ y) (A B : Tensor) :
    majoranaPair x y A B = twoPointUnit / radius (x - y) ^ 6 *
      contract (project A) (transform (inversionMatrix (x - y)) (project B)) :=
  transport_pair Spin.covariant majorana_pair_axis x y hxy A B

theorem scalar_triple (x y z : Point 2) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (A B C : Tensor) :
    scalarKernel ![x, y, z] ![A, B, C] = scalarTriple x y z A B C :=
  transport_triple Scalar.covariant scalar_triple_axis x y z hxy hxz hyz A B C

theorem majorana_triple (x y z : Point 2) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (A B C : Tensor) :
    majoranaKernel ![x, y, z] ![A, B, C] = majoranaTriple x y z A B C :=
  transport_triple Spin.covariant majorana_triple_axis x y z hxy hxz hyz A B C

/-- Every admissible kernel with the scalar readings gives the same
separated Wick contraction. -/
theorem scalar_unique {K : Kernel} (h : IsAdmissible K)
    (hn : axial K longitudinal longitudinal longitudinal = -675 / 32)
    (hw : axial K transverse longitudinal transverse = -126 / 32)
    (x y z : Point 2) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (A B C : Tensor) :
    K ![x, y, z] ![A, B, C] = scalarTriple x y z A B C := by
  obtain ⟨hn', hw'⟩ := readings (-675 / 32) (-126 / 32)
  rw [determined h scalar_admissible (hn.trans hn'.symm) (hw.trans hw'.symm)
    _ (injective_triple hxy hxz hyz), scalar_triple x y z hxy hxz hyz]

/-- Every admissible kernel with the Majorana readings gives the same
separated Wick contraction. -/
theorem majorana_unique {K : Kernel} (h : IsAdmissible K)
    (hn : axial K longitudinal longitudinal longitudinal = -540 / 32)
    (hw : axial K transverse longitudinal transverse = -144 / 32)
    (x y z : Point 2) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (A B C : Tensor) :
    K ![x, y, z] ![A, B, C] = majoranaTriple x y z A B C := by
  obtain ⟨hn', hw'⟩ := readings (-540 / 32) (-144 / 32)
  rw [determined h majorana_admissible (hn.trans hn'.symm) (hw.trans hw'.symm)
    _ (injective_triple hxy hxz hyz), majorana_triple x y z hxy hxz hyz]

/-- The global coefficients in the Ward coordinates multiply the actual
two Wick triangles, with the same polarizations and positions. -/
theorem expansion {K : Kernel} (h : IsAdmissible K) {d : ℝ × ℝ} (hd : WardSum.HasCoordinates K d)
    (x y z : Point 2) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (A B C : Tensor) :
    K ![x, y, z] ![A, B, C] =
      d.1 * scalarTriple x y z A B C + d.2 * majoranaTriple x y z A B C := by
  rw [BasisKernel.expansion h hd _ (injective_triple hxy hxz hyz),
    scalar_triple x y z hxy hxz hyz, majorana_triple x y z hxy hxz hyz]

end StressTensor.IsingIII.TTT.Wick
end
