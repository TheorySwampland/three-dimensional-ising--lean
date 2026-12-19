module

public import StressTensor.IsingIII.TTT.Wick.Identification

/-! The Ward coordinates are exactly the globally unique weights of the
two Wick contractions on separated triples. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

open BasisKernel (scalarKernel majoranaKernel readings)
open WardSum (HasCoordinates)

/-- A single pair of real weights works for all separated triangles. -/
def HasExpansion (K : Kernel) (d : ℝ × ℝ) : Prop :=
  ∀ x y z : Point 2, x ≠ y → x ≠ z → y ≠ z → ∀ A B C : Tensor,
    K ![x, y, z] ![A, B, C] =
      d.1 * scalarTriple x y z A B C + d.2 * majoranaTriple x y z A B C

variable {K : Kernel} {d : ℝ × ℝ}

theorem HasExpansion.axial_eq (h : HasExpansion K d) (A B C : Tensor) :
    axial K A B C = d.1 * axial scalarKernel A B C + d.2 * axial majoranaKernel A B C := by
  have h₁ := neg_ne_zero.mpr pole_ne
  have h₂ := pole_opposite
  have h₃ := pole_ne.symm
  have he := h _ _ _ h₁ h₂ h₃ A B C
  rw [← scalar_triple _ _ _ h₁ h₂ h₃, ← majorana_triple _ _ _ h₁ h₂ h₃] at he
  let w := 8 * (4 * Real.pi) ^ 3
  change w * K ![-pole, 0, pole] ![A, B, C] =
    d.1 * (w * scalarKernel ![-pole, 0, pole] ![A, B, C]) +
      d.2 * (w * majoranaKernel ![-pole, 0, pole] ![A, B, C])
  rw [he]
  ring

/-- Recover the two weights without assuming a priori any regularity of K. -/
theorem HasExpansion.coordinates (h : HasExpansion K d) : HasCoordinates K d := by
  unfold HasCoordinates
  rw [h.axial_eq, h.axial_eq transverse, scalarKernel, majoranaKernel,
    (readings _ _).1, (readings _ _).1, (readings _ _).2, (readings _ _).2]
  constructor <;> ring

theorem hasExpansion_iff (h : IsAdmissible K) : HasExpansion K d ↔ HasCoordinates K d :=
  ⟨HasExpansion.coordinates, expansion h⟩

theorem unique_expansion (h : IsAdmissible K) : ∃! d : ℝ × ℝ, HasExpansion K d :=
  ⟨Ward.coordinates K, expansion h (Ward.coordinates_spec K),
    fun _ he => Ward.coordinates_eq he.coordinates⟩

end StressTensor.IsingIII.TTT.Wick
end
