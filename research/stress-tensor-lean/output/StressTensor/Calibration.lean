module

public import StressTensor.Sampling
public import StressTensor.Template
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Normalization
import UniqueCFT.Field.TwoPointGeometry

/-! One off-axis magnetic pair determines both lattice calibrations. Neither
the TT law nor a uniqueness theorem for continuum stresses is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ r : ℝ × ℝ}
    {K L : MixedKernel} {Δ : ℝ}

/-- The multiplier cleared by a single component observation. -/
def componentUnit (ℓ : ℝ × ℝ) (i j : Fin 3) : ℝ := if i = j then ℓ.1 else ℓ.2

theorem clear_component (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (σ : SpinConfiguration) (x : Site)
    (i j : Fin 3) :
    componentUnit ℓ i j * contract (Matrix.single i j 1) (latticeTensor ℓ σ x) =
      if i = j then -(bond σ x i - (∑ d, bond σ x d) / 3) else -faceAverage σ x i j := by
  rw [contract_single, one_mul]
  by_cases h : i = j
  · simp only [latticeTensor, componentUnit, Matrix.of_apply, h, ite_true,
      mul_div_cancel₀ _ hℓ.1.ne']
  simp only [latticeTensor, componentUnit, Matrix.of_apply, ite_eq_right h,
    mul_div_cancel₀ _ hℓ.2.ne']

/-- An exact finite-mesh identity. Magnetic sites may repeat. -/
theorem clear_lattice (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hr : 0 < r.1 ∧ 0 < r.2) (a : ℝ) (i j : Fin 3)
    {m : ℕ} (p : Fin 1 → Site) (q : Fin m → Site) :
    componentUnit ℓ i j * latticeMoment ν z ℓ a p q ![Matrix.single i j 1] =
      componentUnit r i j * latticeMoment ν z r a p q ![Matrix.single i j 1] := by
  unfold latticeMoment
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, ← mul_assoc, ← mul_div_assoc,
    clear_component hℓ, clear_component hr]

theorem clear_kernel (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hr : 0 < r.1 ∧ 0 < r.2)
    (hK : HasSeparatedLimit ν z ℓ K) (hL : HasSeparatedLimit ν z r L)
    {m : ℕ} {x : Config 2 1} {y : Config 2 m} (h : IsSeparated x y) (i j : Fin 3) :
    componentUnit ℓ i j * K 1 m x y ![Matrix.single i j 1] =
      componentUnit r i j * L 1 m x y ![Matrix.single i j 1] := by
  have hn : ∀ a, 0 < a → IsNearest a x (sample x a) ∧ IsNearest a y (sample y a) :=
    fun _ ha => ⟨nearest x ha, nearest y ha⟩
  have h₁ := (hK 1 m x y h ![Matrix.single i j 1] _ _ hn).const_mul (componentUnit ℓ i j)
  have h₂ := (hL 1 m x y h ![Matrix.single i j 1] _ _ hn).const_mul (componentUnit r i j)
  exact tendsto_nhds_unique (h₁.congr fun a => clear_lattice ν z hℓ hr a i j _ _) h₂

/-- The magnetic insertions are antipodal on a face diagonal. -/
def diagonalPoint : Point 2 := ![1, 1, 0]

theorem diagonalPoint_ne : (0 : Point 2) ≠ diagonalPoint ∧ (0 : Point 2) ≠ -diagonalPoint ∧
    diagonalPoint ≠ -diagonalPoint := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have e := congrFun h 0 <;> norm_num [diagonalPoint] at e

theorem diagonal_projection :
    threePointTensor 0 diagonalPoint (-diagonalPoint) 0 0 = 1 / 6 ∧
    threePointTensor 0 diagonalPoint (-diagonalPoint) 0 1 = 1 / 2 := by
  norm_num [threePointTensor, UniqueCFT.radius_sq_eq_dotProduct, dotProduct, Fin.sum_univ_succ,
    diagonalPoint, Matrix.vecMulVec_apply, Matrix.one_apply]

/-- The shared factor in the two component measurements has a fixed sign
as soon as the magnetic dimension is positive. -/
def diagonalFactor (Δ : ℝ) : ℝ :=
  -(3 * Δ) / (8 * Real.pi) *
    (radius (diagonalPoint - -diagonalPoint) ^ (3 - 2 * Δ) /
      (radius (0 - diagonalPoint) ^ 3 * radius (0 - -diagonalPoint) ^ 3))

theorem diagonalFactor_neg (hd : 0 < Δ) : diagonalFactor Δ < 0 := by
  obtain ⟨hx, hy, hxy⟩ := diagonalPoint_ne
  have h₁ := UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr hx)
  have h₂ := UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr hy)
  have h₃ := UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr hxy)
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity))
    (div_pos (Real.rpow_pos_of_pos h₃ _) (mul_pos (pow_pos h₁ 3) (pow_pos h₂ 3)))

/-- There is at most one calibration even if both candidate kernels have
only the lattice limits and the prescribed magnetic three-point law. -/
theorem calibration_unique (hd : 0 < Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hr : 0 < r.1 ∧ 0 < r.2)
    (hK : HasSeparatedLimit ν z ℓ K) (hL : HasSeparatedLimit ν z r L)
    (h3K : HasMagneticThreePoint Δ K) (h3L : HasMagneticThreePoint Δ L) : ℓ = r := by
  obtain ⟨hx, hy, hxy⟩ := diagonalPoint_ne
  have he (j : Fin 3) (hj : threePointTensor 0 diagonalPoint (-diagonalPoint) 0 j ≠ 0) :
      componentUnit ℓ 0 j = componentUnit r 0 j := by
    have h := clear_kernel hℓ hr hK hL (separated_triple hx hy hxy) 0 j
    rw [h3K _ _ _ hx hy hxy, h3L _ _ _ hx hy hxy, contract_single, one_mul] at h
    exact mul_right_cancel₀ (mul_ne_zero (diagonalFactor_neg hd).ne hj) h
  exact Prod.ext (he 0 (by rw [diagonal_projection.1]; norm_num))
    (he 1 (by rw [diagonal_projection.2]; norm_num))

end StressTensor
end
