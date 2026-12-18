module

public import StressTensor.Affine.Translation.Shift
public import UniqueCFT.Lattice.Sharp.Cell

/-! Block averages as orthogonal projectors. Empty labels are allowed,
so no geometric argument needs a surjective labeling on boundary cells. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open QFTModel.Ising3D
open UniqueCFT.Sharp (cellMean cellMean_adjoint cellMean_idem cell_card_pos)
open scoped RealInnerProductSpace

variable {D : Finset Site} {κ : Type} [DecidableEq κ] (π : ↥D → κ)

/-- Low modes of a finite report, written in the original ambient coordinates. -/
def block : Space D →ₗ[ℝ] Space D where
  toFun y := WithLp.toLp 2 (cellMean π (fun i => y i))
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, cellMean, Finset.sum_add_distrib, add_div]
  map_smul' a x := by
    ext i
    simp only [PiLp.smul_apply, cellMean, smul_eq_mul,
      RingHom.id_apply, ← Finset.mul_sum, mul_div_assoc]

@[simp] theorem block_apply (x : Space D) (i : ↥D) :
    block π x i = cellMean π (fun j => x j) i := rfl

/-- Coefficient in the unit constant direction of a single block. -/
def coeff (k : κ) (y : Space D) : ℝ :=
  (∑ i ∈ UniqueCFT.Sharp.cell π k, y i) / Real.sqrt (UniqueCFT.Sharp.cell π k).card

theorem block_idem (x : Space D) : block π (block π x) = block π x := by
  ext i
  simp only [block_apply, cellMean_idem]

theorem block_adjoint (x y : Space D) : ⟪block π x, y⟫ = ⟪x, block π y⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply, block_apply]
  simpa only [mul_comm] using cellMean_adjoint π (fun i => x i) (fun i => y i)

theorem block_orthogonal (x y : Space D) : ⟪block π x, y - block π y⟫ = 0 := by
  rw [block_adjoint, map_sub, block_idem, sub_self, inner_zero_right]

theorem block_norm_sq (x : Space D) : ‖block π x‖ ^ 2 + ‖x - block π x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := norm_add_sq_real (block π x) (x - block π x)
  rw [block_orthogonal, mul_zero, add_zero, add_sub_cancel] at h
  exact h.symm

theorem block_norm_le (x : Space D) : ‖block π x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (block_norm_sq π x))

theorem block_norm [Fintype κ] (x : Space D) :
    ‖block π x‖ ^ 2 = ∑ k, (coeff π k x) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_congr rfl fun k _ => ?_
  let C := UniqueCFT.Sharp.cell π k
  have he : ∑ i ∈ C, block π x i ^ 2 =
      ∑ _i ∈ C, ((∑ j ∈ C, x j) / C.card) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [block_apply, cellMean, (UniqueCFT.Sharp.mem_cell π).mp hi]
  change (∑ i ∈ C, block π x i ^ 2) = ((∑ j ∈ C, x j) / Real.sqrt C.card) ^ 2
  rw [he, Finset.sum_const, nsmul_eq_mul, div_pow, div_pow, Real.sq_sqrt (by positivity)]
  by_cases hz : (C.card : ℝ) = 0
  · simp [hz]
  field_simp

end StressTensor.Affine.Translation
end
