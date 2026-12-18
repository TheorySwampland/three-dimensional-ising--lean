module

public import StressTensor.Measurement.Triple.Signal
public import StressTensor.Measurement.Pair.Basic
import StressTensor.ThreePoint.Weight

/-! A common antipodal pair on the direction (2,1,0) detects both double
mirror channels. The two contractions with the three-point tensor are
3/5 and 2/5. Compact probes follow from the three-point law alone. -/

@[expose] public section
noncomputable section
namespace StressTensor.Measurement

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct)

variable {K : MixedKernel} {Δ c : ℝ} {A : Tensor}

def shearPoint : Point 2 := ![2, 1, 0]

theorem shearPoint_ne : (0 : Point 2) ≠ shearPoint ∧ (0 : Point 2) ≠ -shearPoint ∧
    shearPoint ≠ -shearPoint := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have he := congrFun h 0 <;>
    norm_num [shearPoint] at he

theorem shear_projection :
    contract shear (threePointTensor 0 shearPoint (-shearPoint)) = 3 / 5 ∧
    contract (symmetricProbe 1) (threePointTensor 0 shearPoint (-shearPoint)) = 2 / 5 := by
  have hs : (threePointTensor 0 shearPoint (-shearPoint)).IsSymm := by
    show (threePointTensor 0 shearPoint (-shearPoint)).transpose = _
    simp only [threePointTensor, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_vecMulVec, Matrix.transpose_one]
  rw [shear_contract, symmetricProbe_contract hs]
  norm_num [threePointTensor, radius_sq_eq_dotProduct, dotProduct, Fin.sum_univ_succ,
    Matrix.vecMulVec_apply, Matrix.one_apply, shearPoint]

/-- The sign is fixed by the coefficient and the contraction, independently
of the power of the magnetic field. -/
theorem shear_point_neg (h3 : ThreePoint.HasThreePoint Δ K c) (hc : c < 0)
    (hA : 0 < contract A (threePointTensor 0 shearPoint (-shearPoint))) :
    K 1 2 ![0] ![shearPoint, -shearPoint] ![A] < 0 := by
  obtain ⟨hx, hy, hxy⟩ := shearPoint_ne
  rw [h3 _ _ _ hx hy hxy]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hc (ThreePoint.weight_pos Δ hx hy hxy)) hA

theorem exists_window_of_projection (h3 : ThreePoint.HasThreePoint Δ K c) (hc : c < 0)
    (hs : A.IsSymm) (hA : 0 < contract A (threePointTensor 0 shearPoint (-shearPoint))) :
    Nonempty (PolarizedWindow K A) := by
  obtain ⟨hx, hy, hxy⟩ := shearPoint_ne
  refine exists_antipodal_window hs hx hy hxy ?_ (shear_point_neg h3 hc hA)
    (fun h => (three_point_smooth h3 _ h).continuousAt)
  refine lt_of_lt_of_le ?_ (norm_le_pi_norm shearPoint 0)
  norm_num [shearPoint]

private theorem coefficient_neg (hd : 0 < Δ) : -(3 * Δ) / (8 * Real.pi) < 0 := by
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

/-- A test for the bond difference P₀ − P₁. -/
theorem exists_shear_window (h3 : HasMagneticThreePoint Δ K) (hd : 0 < Δ) :
    Nonempty (PolarizedWindow K shear) :=
  exists_window_of_projection ((ThreePoint.normalized_iff Δ K).mp h3)
    (coefficient_neg hd) shear_symmetric (by rw [shear_projection.1]; norm_num)

/-- A test for the four incident face diagonals. -/
theorem exists_face_window (h3 : HasMagneticThreePoint Δ K) (hd : 0 < Δ) :
    Nonempty (PolarizedWindow K (symmetricProbe 1)) :=
  exists_window_of_projection ((ThreePoint.normalized_iff Δ K).mp h3)
    (coefficient_neg hd) (symmetricProbe_symm 1) (by rw [shear_projection.2]; norm_num)

theorem exists_component_window (h3 : HasMagneticThreePoint Δ K) (hd : 0 < Δ)
    (j : Fin 3) (hj : j = 0 ∨ j = 1) : Nonempty (ProbeWindow K j) := by
  obtain ⟨hx, hy, hxy⟩ := diagonalPoint_ne
  refine exists_antipodal_window (symmetricProbe_symm j) hx hy hxy ?_
    (symmetricProbe_neg h3 hd j hj) (fun h => signal_continuous_of_three_point h3 _ h)
  refine lt_of_lt_of_le ?_ (norm_le_pi_norm diagonalPoint 0)
  norm_num [diagonalPoint]

end StressTensor.Measurement
end
