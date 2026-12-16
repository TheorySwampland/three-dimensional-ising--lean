module

public import UniqueCFT.Geometry.Generator

/-! The local special-conformal parameter. Interchanging the global
parameter and the cell center in the special map gives the exact new
parameter after translation. Rescaling multiplies it by the cell width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- Parameter in a chart centered at z with width r. -/
def localParameter (b z : Point 2) (r : ℝ) : Point 2 := r • specialMap z b

theorem specialDenom_comm (b z : Point 2) : specialDenom b z = specialDenom z b := by
  rw [specialDenom, specialDenom, dotProduct_comm b z, mul_comm (sqLength b)]

theorem localParameter_eq (b z : Point 2) (r : ℝ) :
    localParameter b z r = (r / specialDenom b z) • (b - sqLength b • z) := by
  rw [localParameter, specialMap, smul_smul, div_eq_mul_inv, specialDenom_comm]

variable {b z : Point 2}

/-- The local parameter has a single small-denominator factor in its
squared magnitude. -/
theorem sqLength_localParameter (hz : 0 < specialDenom b z) (r : ℝ) :
    sqLength (localParameter b z r) = r ^ 2 * (sqLength b / specialDenom b z) := by
  rw [localParameter, sqLength_smul, sqLength_specialMap (by rwa [← specialDenom_comm] :
    0 < specialDenom z b), specialDenom_comm b z]

/-- Exact square of the error made by replacing the local parameter
with the signed leading term. It vanishes to fourth order in b. -/
theorem sqLength_localParameter_sub (hz : 0 < specialDenom b z) (r : ℝ) :
    sqLength (localParameter b z r - r • b) =
      r ^ 2 * (sqLength b ^ 2 * sqLength z / specialDenom b z) := by
  rw [localParameter, ← smul_sub, sqLength_smul]
  have h (x y : Point 2) :
      sqLength (x - y) = sqLength x + sqLength y - 2 * (x ⬝ᵥ y) := by
    simp only [sqLength, sub_dotProduct, dotProduct_sub, dotProduct_comm y x]
    ring
  rw [h, sqLength_specialMap (by rwa [← specialDenom_comm] : 0 < specialDenom z b),
    specialMap, ← specialDenom_comm b z]
  simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul, dotProduct_comm z b]
  field_simp
  simp only [sqLength, specialDenom]
  ring

/-- Multiplicativity of the inverse local length factor on recentering. -/
theorem specialDenom_recenter (hz : 0 < specialDenom b z) (r : ℝ) (x : Point 2) :
    specialDenom b (z + r • x) = specialDenom b z *
      specialDenom (localParameter b z r) x := by
  conv_rhs => rhs; unfold specialDenom
  rw [specialDenom, sqLength_localParameter hz, localParameter_eq]
  simp only [dotProduct_add, smul_dotProduct, sub_dotProduct, dotProduct_smul, smul_eq_mul]
  have h : sqLength (z + r • x) = sqLength z + 2 * r * (z ⬝ᵥ x) + r ^ 2 * sqLength x := by
    simp only [sqLength, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm x z]
    ring
  rw [h]
  field_simp
  unfold specialDenom
  ring

end UniqueCFT.Observation
end
