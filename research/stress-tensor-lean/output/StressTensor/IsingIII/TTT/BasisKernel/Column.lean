module

public import StressTensor.IsingIII.TTT.BasisKernel.Space
public import StressTensor.IsingIII.TTT.Ward.Coordinate

/-! The two numerical reference columns form a basis of the separated
restriction space. Each column is itself an admissible three-point kernel. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

open WardSum

def scalarKernel : Kernel := kernel (-675 / 32) (-126 / 32)

def majoranaKernel : Kernel := kernel (-540 / 32) (-144 / 32)

theorem scalar_admissible : IsAdmissible scalarKernel := admissible _ _

theorem majorana_admissible : IsAdmissible majoranaKernel := admissible _ _

theorem scalar_coordinates : HasCoordinates scalarKernel (1, 0) := by
  rw [HasCoordinates, scalarKernel, (readings _ _).1, (readings _ _).2]
  norm_num

theorem majorana_coordinates : HasCoordinates majoranaKernel (0, 1) := by
  rw [HasCoordinates, majoranaKernel, (readings _ _).1, (readings _ _).2]
  norm_num

/-- Conversion from the two standard units to the two axial amplitudes. -/
def columnChange : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun d := (-(675 * d.1 + 540 * d.2) / 32, -(126 * d.1 + 144 * d.2) / 32)
  invFun a := ((144 * (-32 * a.1) - 540 * (-32 * a.2)) / 29160,
    (675 * (-32 * a.2) - 126 * (-32 * a.1)) / 29160)
  map_add' d e := by apply Prod.ext <;> simp <;> ring
  map_smul' c d := by apply Prod.ext <;> simp <;> ring
  left_inv d := by apply Prod.ext <;> dsimp <;> ring
  right_inv d := by apply Prod.ext <;> dsimp <;> ring

/-- The two numerical columns, now a basis in the space of separated
kernels. The labels refer to units, with no free-field axiom. -/
def columnBasis : Module.Basis (Fin 2) ℝ space :=
  (Module.Basis.finTwoProd ℝ).map (columnChange.trans readingEquiv)

theorem column_zero : (columnBasis 0).val = restriction scalarKernel := by
  rw [columnBasis, Module.Basis.map_apply, Module.Basis.finTwoProd_zero,
    LinearEquiv.trans_apply, show columnChange (1, 0) = (-675 / 32, -126 / 32) by
      apply Prod.ext <;> norm_num [columnChange]]
  rfl

theorem column_one : (columnBasis 1).val = restriction majoranaKernel := by
  rw [columnBasis, Module.Basis.map_apply, Module.Basis.finTwoProd_one,
    LinearEquiv.trans_apply, show columnChange (0, 1) = (-540 / 32, -144 / 32) by
      apply Prod.ext <;> norm_num [columnChange]]
  rfl

theorem columns_independent :
    LinearIndependent ℝ ![restriction scalarKernel, restriction majoranaKernel] := by
  have he : ![restriction scalarKernel, restriction majoranaKernel] =
      space.subtype ∘ columnBasis := by
    funext i
    fin_cases i
    · exact column_zero.symm
    · exact column_one.symm
  rw [he]
  exact columnBasis.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr space.subtype_injective)

/-- Global decomposition using the same two explicit kernels for every
configuration and polarization. -/
theorem expansion {K : Kernel} (h : IsAdmissible K) {d : ℝ × ℝ} (hd : HasCoordinates K d)
    (x : Config 2 3) (hx : Function.Injective x) (A : Fin 3 → Tensor) :
    K x A = d.1 * scalarKernel x A + d.2 * majoranaKernel x A := by
  obtain ⟨Q, r, hQ, hr, he⟩ := frame_exists (hx.ne (by decide : (0 : Fin 3) ≠ 1)) (x 2)
  rw [Ward.decompose h hd hx hQ hr he, scalarKernel, majoranaKernel,
    kernel_frame _ _ hx hQ hr he, kernel_frame _ _ hx hQ hr he]
  rfl

end StressTensor.IsingIII.TTT.BasisKernel
end
