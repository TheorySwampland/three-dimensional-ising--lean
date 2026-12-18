module

public import StressTensor.Calibration
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward

/-! The same magnetic pair detects each lattice shear channel independently.
All mesh limits here use the full positive real filter. -/

@[expose] public section
noncomputable section
namespace StressTensor.Measurement

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {K : MixedKernel} {Δ : ℝ} {ν : CriticalState}
    {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}

/-- The two entries singled out by the face-diagonal pair do not vanish. -/
theorem component_neg (h3 : HasMagneticThreePoint Δ K) (hd : 0 < Δ)
    (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    K 1 2 ![0] ![diagonalPoint, -diagonalPoint] ![Matrix.single 0 j 1] < 0 := by
  obtain ⟨hx, hy, hxy⟩ := diagonalPoint_ne
  rw [h3 _ _ _ hx hy hxy, contract_single, one_mul]
  apply mul_neg_of_neg_of_pos (diagonalFactor_neg hd)
  rcases hj with rfl | rfl
  · rw [diagonal_projection.1]; norm_num
  · rw [diagonal_projection.2]; norm_num

theorem component_ne (h3 : HasMagneticThreePoint Δ K) (hd : 0 < Δ)
    (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    K 1 2 ![0] ![diagonalPoint, -diagonalPoint] ![Matrix.single 0 j 1] ≠ 0 :=
  (component_neg h3 hd j hj).ne

/-- A symmetric polarization that reads precisely the (0,j)-entry on
any symmetric tensor. For j = 0 it is the diagonal coordinate projection. -/
def symmetricProbe (j : Fin 3) : Tensor :=
  (1 / 2 : ℝ) • (Matrix.single 0 j 1 + Matrix.single j 0 1)

theorem symmetricProbe_symm (j : Fin 3) : (symmetricProbe j).IsSymm := by
  show (symmetricProbe j).transpose = symmetricProbe j
  simp [symmetricProbe, add_comm]

theorem symmetricProbe_contract {A : Tensor} (ha : A.IsSymm) (j : Fin 3) :
    contract (symmetricProbe j) A = A 0 j := by
  have ha' : A j 0 = A 0 j := congrArg (fun B : Tensor => B 0 j) ha.eq
  have hadd (B C : Tensor) : contract (B + C) A = contract B A + contract C A := by
    simp only [contract, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [symmetricProbe, contract_smul_left, hadd, contract_single, contract_single, ha']
  ring

theorem symmetricProbe_lattice (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (x : Site) (j : Fin 3) :
    contract (symmetricProbe j) (latticeTensor ℓ σ x) = latticeTensor ℓ σ x 0 j :=
  symmetricProbe_contract (tensor_symmetric ℓ σ x) j

theorem symmetricProbe_component (h3 : HasMagneticThreePoint Δ K) (j : Fin 3) :
    K 1 2 ![0] ![diagonalPoint, -diagonalPoint] ![symmetricProbe j] =
      K 1 2 ![0] ![diagonalPoint, -diagonalPoint] ![Matrix.single 0 j 1] := by
  obtain ⟨hx, hy, hxy⟩ := diagonalPoint_ne
  have hs : (threePointTensor 0 diagonalPoint (-diagonalPoint)).IsSymm := by
    show (threePointTensor 0 diagonalPoint (-diagonalPoint)).transpose = _
    simp only [threePointTensor, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_vecMulVec, Matrix.transpose_one]
  rw [h3 _ _ _ hx hy hxy, h3 _ _ _ hx hy hxy, symmetricProbe_contract hs,
    contract_single, one_mul]

theorem symmetricProbe_neg (h3 : HasMagneticThreePoint Δ K) (hd : 0 < Δ)
    (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    K 1 2 ![0] ![diagonalPoint, -diagonalPoint] ![symmetricProbe j] < 0 := by
  rw [symmetricProbe_component h3]
  exact component_neg h3 hd j hj

/-- The sign is detected using a single real-radius family of samples.
There is no parity restriction on the two chosen representatives. -/
theorem tendsto_component_radius (hl : HasSeparatedLimit ν z ℓ K)
    (h3 : HasMagneticThreePoint Δ K) (j : Fin 3) :
    Tendsto (fun R : ℝ => latticeMoment ν z ℓ R⁻¹ ![0]
        (sample ![diagonalPoint, -diagonalPoint] R⁻¹) ![symmetricProbe j])
      atTop (𝓝 (K 1 2 ![0] ![diagonalPoint, -diagonalPoint] ![Matrix.single 0 j 1])) := by
  obtain ⟨hx, hy, hxy⟩ := diagonalPoint_ne
  rw [← symmetricProbe_component h3]
  have h0 (a : ℝ) (ha : 0 < a) : IsNearest a ![0] ![0] := by
    intro i d
    fin_cases i
    simp [latticePoint]
    positivity
  exact (hl 1 2 _ _ (separated_triple hx hy hxy) ![symmetricProbe j]
    (fun _ => ![0]) (sample ![diagonalPoint, -diagonalPoint])
    (fun a ha => ⟨h0 a ha, nearest _ ha⟩)).comp tendsto_inv_atTop_nhdsGT_zero

end StressTensor.Measurement
end
