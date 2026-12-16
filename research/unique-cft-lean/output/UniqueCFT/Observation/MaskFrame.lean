module

public import UniqueCFT.Observation.MaskParameter

/-! Exact Euclidean change of coordinates for an observation in a local
box. The residual linear factor after extracting the scalar dilation is
orthogonal. No field covariance beyond similarities is used here. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- Orthogonal part of the first-order change of coordinates at z. -/
def localFrame (b z : Point 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec b z +
    (2 : ℝ) • Matrix.vecMulVec (specialMap b z) (b - sqLength b • z)

theorem localFrame_mulVec (b z x : Point 2) :
    (localFrame b z).mulVec x =
      x - (2 * (z ⬝ᵥ x)) • b + (2 * ((b - sqLength b • z) ⬝ᵥ x)) • specialMap b z := by
  simp only [localFrame, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

theorem localFrame_transpose_mulVec (b z x : Point 2) :
    (localFrame b z).transpose.mulVec x =
      x - (2 * (b ⬝ᵥ x)) • z + (2 * (specialMap b z ⬝ᵥ x)) • (b - sqLength b • z) := by
  simp only [localFrame, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

variable {b z : Point 2}

/-- Compute the component of a rotated vector parallel to the translated
origin before expanding the transpose. -/
private theorem localFrame_dot_map (hz : 0 < specialDenom b z) (x : Point 2) :
    specialMap b z ⬝ᵥ (localFrame b z).mulVec x =
      z ⬝ᵥ x + sqLength z * ((b - sqLength b • z) ⬝ᵥ x) / specialDenom b z := by
  have hh : specialMap b z ⬝ᵥ specialMap b z = sqLength z / specialDenom b z :=
    sqLength_specialMap hz
  rw [localFrame_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, hh]
  simp only [specialMap, smul_dotProduct, sub_dotProduct, smul_eq_mul, dotProduct_comm z b]
  field_simp
  simp only [specialDenom, sqLength]
  ring

theorem localFrame_orthogonal (hz : 0 < specialDenom b z) :
    (localFrame b z).transpose * localFrame b z = 1 := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, localFrame_transpose_mulVec, localFrame_dot_map hz,
    localFrame_mulVec, Matrix.one_mulVec]
  funext i
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, sub_dotProduct, smul_dotProduct,
    specialMap, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  simp only [specialDenom, sqLength]
  ring

/-- The quadratic term of the recentered numerator rotates in the same
frame as its linear term. -/
private theorem localFrame_parameter (hz : 0 < specialDenom b z) (r : ℝ) :
    (localFrame b z).mulVec (localParameter b z r) =
      r • (b + sqLength b • specialMap b z) := by
  rw [localFrame_mulVec, localParameter_eq]
  funext i
  simp only [specialMap, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, dotProduct_smul,
    smul_dotProduct, sub_dotProduct, dotProduct_sub, smul_eq_mul, dotProduct_comm z b]
  field_simp
  simp only [specialDenom, sqLength]
  ring

/-- The exact change of variables away from both poles, with an arbitrary
signed parameter b and local width r. -/
theorem specialMap_recenter (hz : 0 < specialDenom b z) {r : ℝ} {x : Point 2}
    (hx : 0 < specialDenom (localParameter b z r) x) :
    specialMap b (z + r • x) = specialMap b z + (r / specialDenom b z) •
      (localFrame b z).mulVec (specialMap (localParameter b z r) x) := by
  conv_rhs => rhs; rhs; rhs; unfold specialMap
  rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, localFrame_parameter hz,
    localFrame_mulVec]
  have hl : sqLength (z + r • x) = sqLength z + 2 * r * (z ⬝ᵥ x) + r ^ 2 * sqLength x := by
    simp only [sqLength, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm x z]
    ring
  conv_lhs => unfold specialMap
  rw [hl, specialDenom_recenter hz]
  funext i
  simp only [specialMap, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  have he : specialDenom (localParameter b z r) x =
      1 - 2 * ((r / specialDenom b z) * ((b - sqLength b • z) ⬝ᵥ x)) +
        r ^ 2 * (sqLength b / specialDenom b z) * sqLength x := by
    rw [specialDenom, sqLength_localParameter hz, localParameter_eq, smul_dotProduct, smul_eq_mul]
  rw [he]
  field_simp
  ring

end UniqueCFT.Observation
end
