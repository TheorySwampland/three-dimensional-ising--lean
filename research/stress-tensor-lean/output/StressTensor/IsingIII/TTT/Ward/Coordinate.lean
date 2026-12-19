module

public import StressTensor.IsingIII.TTT.Reconstruction
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.WardSum.Definition

/-! The two axial columns specify units in the space of tensor structures.
The coordinate calculation does not require a free-field construction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Ward

open Filter Matrix MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open scoped Topology

open WardSum

variable {K : Kernel} {d : ℝ × ℝ}

/-- Inverse of the numerical axial columns in real-scalar, Majorana order. -/
def coordinates (K : Kernel) : ℝ × ℝ :=
  let a := -32 * axial K longitudinal longitudinal longitudinal
  let b := -32 * axial K transverse longitudinal transverse
  ((144 * a - 540 * b) / 29160, (675 * b - 126 * a) / 29160)

theorem determinant : (675 : ℝ) * 144 - 540 * 126 = 29160 := by norm_num

theorem coordinates_spec (K : Kernel) : HasCoordinates K (coordinates K) := by
  unfold HasCoordinates coordinates
  constructor <;> ring

theorem coordinates_eq (hd : HasCoordinates K d) : d = coordinates K := by
  obtain ⟨h₁, h₂⟩ := hd
  apply Prod.ext <;> simp only [coordinates, h₁, h₂] <;> ring

theorem coordinates_unique (K : Kernel) : ∃! d : ℝ × ℝ, HasCoordinates K d :=
  ⟨coordinates K, coordinates_spec K, fun _ hd => coordinates_eq hd⟩

/-- The reference column with the normalization of one real scalar. -/
def scalarColumn (Q : Tensor) (x : Config 2 3) (A : Fin 3 → Tensor) : ℝ :=
  reconstruct Q x A (-675 / 32) (-126 / 32)

/-- The reference column with the normalization of one Majorana fermion. -/
def majoranaColumn (Q : Tensor) (x : Config 2 3) (A : Fin 3 → Tensor) : ℝ :=
  reconstruct Q x A (-540 / 32) (-144 / 32)

/-- Explicit two-column decomposition at each separated triple and in
every adapted frame. The frame and both columns are independent of K. -/
theorem decompose (h : IsAdmissible K) (hd : HasCoordinates K d)
    {x : Config 2 3} (hx : Function.Injective x) {Q : Tensor} {r : ℝ}
    (hQ : Q.transpose * Q = 1) (hr : 0 < r)
    (he : r • Q.mulVec pole = displacement (x 0) (x 1) (x 2)) (A : Fin 3 → Tensor) :
    K x A = d.1 * scalarColumn Q x A + d.2 * majoranaColumn Q x A := by
  rw [reconstruct_eq hx hQ hr he A h, scalarColumn, majoranaColumn,
    reconstruct_linear, reconstruct_linear Q x A (-675 / 32), reconstruct_linear Q x A (-540 / 32)]
  have ha : axial K longitudinal longitudinal longitudinal = -(675 * d.1 + 540 * d.2) / 32 := by
    linarith only [hd.1]
  have hb : axial K transverse longitudinal transverse = -(126 * d.1 + 144 * d.2) / 32 := by
    linarith only [hd.2]
  rw [ha, hb]
  ring

/-- One common choice of the two columns works across all admissible
kernels, even if they come from different stress realizations. -/
theorem universal_decomposition (x : Config 2 3) (hx : Function.Injective x) :
    ∃ (Q : Tensor) (r : ℝ), Q.transpose * Q = 1 ∧ 0 < r ∧
      r • Q.mulVec pole = displacement (x 0) (x 1) (x 2) ∧
      ∀ (A : Fin 3 → Tensor) (K : Kernel) (d : ℝ × ℝ), IsAdmissible K → HasCoordinates K d →
        K x A = d.1 * scalarColumn Q x A + d.2 * majoranaColumn Q x A := by
  obtain ⟨Q, r, hQ, hr, hd⟩ := frame_exists (hx.ne (by decide : (0 : Fin 3) ≠ 1)) (x 2)
  exact ⟨Q, r, hQ, hr, hd, fun A _ _ h hk => decompose h hk hx hQ hr hd A⟩

/-- Both columns contribute the same multiple to the polarization trace. -/
theorem coordinate_trace (hd : HasCoordinates K d) :
    4 / 9 * (alpha K + 15 * gamma K) = -(45 / 2) * (d.1 + d.2) := by
  unfold alpha gamma
  linarith only [hd.1, hd.2]

end StressTensor.IsingIII.TTT.Ward
end
