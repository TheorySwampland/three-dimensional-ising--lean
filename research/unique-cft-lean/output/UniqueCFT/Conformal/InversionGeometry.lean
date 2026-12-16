module

public import UniqueCFT.Geometry.Generator
public import UniqueCFT.Conformal.Special

/-! Decompose inversion into a pole-free special conformal path, two
translations, and a reflection. A single unit vector transverse to all
insertions suffices for every point of the whole path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- Choose a unit direction that avoids all nonzero insertions up to collinearity.
Only finitely many slopes in the first coordinate plane are forbidden. -/
theorem exists_transverse_unit {n : ℕ} (x : Config 2 n) (hx : ∀ i, x i ≠ 0) :
    ∃ b : Point 2, sqLength b = 1 ∧ ∀ i (r : ℝ), x i ≠ r • b := by
  obtain ⟨t, ht⟩ := (Set.finite_range (fun i => x i 1 / x i 0)).exists_notMem
  let u : Point 2 := ![1, t, 0]
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [u] at h0
  have hr : radius u ≠ 0 := by
    have hp := sqLength_pos hu
    rw [← radius_sq] at hp
    intro he
    simp [he] at hp
  refine ⟨(radius u)⁻¹ • u, ?_, ?_⟩
  · rw [sqLength_smul, ← radius_sq]
    field_simp
  · intro i r he
    rw [smul_smul] at he
    have hk : r * (radius u)⁻¹ ≠ 0 := by
      intro h
      exact hx i (by rw [he, h, zero_smul])
    apply ht
    refine ⟨i, ?_⟩
    change x i 1 / x i 0 = t
    rw [he]
    simp only [Pi.smul_apply, smul_eq_mul, u, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    exact mul_div_cancel_left₀ _ hk

/-- Square completion for the path through a translated insertion. -/
theorem specialDenom_translate {b : Point 2} (hb : sqLength b = 1) (x : Point 2) (t : ℝ) :
    specialDenom (t • b) (x + b) = sqLength ((1 - t) • b - t • x) := by
  have h : b ⬝ᵥ b = 1 := hb
  simp only [specialDenom, sqLength, sub_dotProduct, dotProduct_sub, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h, dotProduct_comm x b]
  ring

/-- Transversality keeps the pole off the configuration for all real parameters. -/
theorem specialDenom_translate_pos {b x : Point 2} (hb : sqLength b = 1)
    (hx : ∀ r : ℝ, x ≠ r • b) (t : ℝ) : 0 < specialDenom (t • b) (x + b) := by
  rw [specialDenom_translate hb]
  apply sqLength_pos
  intro he
  by_cases ht : t = 0
  · have h0 : b = 0 := by simpa [ht] using he
    simp [h0, sqLength] at hb
  · apply hx (t⁻¹ * (1 - t))
    rw [← smul_smul, sub_eq_zero.mp he, inv_smul_smul₀ ht]

/-- At the endpoint the denominator equals the squared distance to the origin. -/
theorem specialDenom_translate_one {b : Point 2} (hb : sqLength b = 1) (x : Point 2) :
    specialDenom b (x + b) = sqLength x := by
  simpa [sqLength, neg_dotProduct, dotProduct_neg] using specialDenom_translate hb x 1

/-- Orthogonal reflection across the plane with unit normal b. -/
def axisReflection (b : Point 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec b b

theorem axisReflection_mulVec (b x : Point 2) :
    (axisReflection b).mulVec x = x - (2 * (b ⬝ᵥ x)) • b := by
  rw [axisReflection, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

theorem axisReflection_orthogonal {b : Point 2} (hb : sqLength b = 1) :
    (axisReflection b).transpose * axisReflection b = 1 := by
  have ht : (axisReflection b).transpose = axisReflection b := by
    simp only [axisReflection, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  rw [ht, Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, axisReflection_mulVec, axisReflection_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, show b ⬝ᵥ b = 1 from hb]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Translate, apply the special map, then undo the final isometry to get inversion. -/
theorem specialMap_translate {b x : Point 2} (hb : sqLength b = 1) (hx : x ≠ 0) :
    specialMap b (x + b) =
      (axisReflection b).mulVec ((radius x ^ 2)⁻¹ • x) + -b := by
  have h : b ⬝ᵥ b = 1 := hb
  have hl : sqLength (x + b) = sqLength x + 2 * (b ⬝ᵥ x) + 1 := by
    simp only [sqLength, add_dotProduct, dotProduct_add, h, dotProduct_comm x b]
    ring
  have hp := sqLength_pos hx
  rw [specialMap, specialDenom_translate_one hb, hl, axisReflection_mulVec, radius_sq,
    dotProduct_smul]
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  field_simp
  ring

end UniqueCFT
end
