module

public import StressTensor.TwoPoint.Orbit
import StressTensor.Template

/-! The six coordinate and face-diagonal dyads span symmetric real
three-by-three matrices. This elementary polarization argument avoids any
choice of eigenbasis or decomposition of a rotation representation. -/

@[expose] public section
noncomputable section
namespace StressTensor.TwoPoint

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)

variable {K : MixedKernel} {Δ : ℝ}

/-- A real linear test vanishing on all unit dyads vanishes on every
symmetric matrix. -/
theorem vanish_of_unit_dyad (L : Tensor → ℝ) (hadd : ∀ A B, L (A+B) = L A + L B)
    (hsmul : ∀ (c : ℝ) (A : Tensor), L (c • A) = c * L A)
    (hd : ∀ u : Point 2, radius u = 1 → L (vecMulVec u u) = 0)
    (A : Tensor) (hA : A.IsSymm) : L A = 0 := by
  have hall (u : Point 2) : L (vecMulVec u u) = 0 := by
    by_cases hu : u = 0
    · simpa [hu] using hsmul 0 0
    obtain ⟨Q, hQ, h⟩ := UniqueCFT.exists_orthogonal_direction axis_radius hu
    have he := hd (Q *ᵥ axis) ((radius_mulVec hQ axis).trans axis_radius)
    rw [← h, smul_vecMulVec, vecMulVec_smul, hsmul, hsmul, he, mul_zero, mul_zero]
  let d (x y z : ℝ) := vecMulVec ![x,y,z] ![x,y,z]
  have hexp : A =
      (A 0 0 - A 0 1 - A 0 2) • d 1 0 0 +
      (A 1 1 - A 0 1 - A 1 2) • d 0 1 0 +
      (A 2 2 - A 0 2 - A 1 2) • d 0 0 1 +
      A 0 1 • d 1 1 0 + A 0 2 • d 1 0 1 + A 1 2 • d 0 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [d, vecMulVec_apply, hA.apply 0 1, hA.apply 0 2, hA.apply 1 2] <;> ring
  rw [hexp]
  simp only [hadd, hsmul, d, hall, mul_zero, add_zero]

theorem tangent_formula (hp : IsPrimary Δ K) (A B : Tensor)
    (hA : A.IsSymm) (hB : B.trace = 0) :
    tangentPair K A B = coefficient K * contract A B := by
  refine sub_eq_zero.mp (vanish_of_unit_dyad
    (fun C => tangentPair K C B - coefficient K * contract C B) ?_ ?_ ?_ A hA)
  · intro C D
    have h : contract (C + D) B = contract C B + contract D B := by
      simp only [contract, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [tangentPair, pair_add_left, h]
    ring
  · intro c C
    simp only [tangentPair, pair_smul_left, contract_smul_left]
    ring
  · exact fun u hu => sub_eq_zero.mpr (unit_pair hp hu B hB)

theorem reference_formula (hp : IsPrimary Δ K) (A B : Tensor)
    (hA : A.IsSymm) (hB : B.trace = 0) :
    pair K 0 axis A B = coefficient K * contract A (transform (inversionMatrix axis) B) := by
  have h := tangent_formula hp A (transform (inversionMatrix axis) B) hA
    ((transform_trace (reflection_orthogonal axis_ne) B).trans hB)
  rwa [tangentPair, reflection_transform axis_ne] at h

end StressTensor.TwoPoint
end
