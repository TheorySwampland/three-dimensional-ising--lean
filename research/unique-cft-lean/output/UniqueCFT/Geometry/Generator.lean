module

public import UniqueCFT.Geometry.Special

/-! Algebraic identities for special conformal transformations.
The inverse uses the opposite parameter and the same finite domain test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- The coordinate quadratic form agrees with the squared Euclidean radius. -/
theorem radius_sq (x : Point 2) : radius x ^ 2 = sqLength x := by
  rw [radius, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [sqLength, dotProduct, sq]

/-- The Euclidean quadratic form is strictly positive off the origin. -/
theorem sqLength_pos {x : Point 2} (hx : x ≠ 0) : 0 < sqLength x := by
  rw [← radius_sq, radius]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h : 0 < ∑ j, (x j) ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  rw [Real.sq_sqrt h.le]
  exact h

theorem sqLength_smul (a : ℝ) (x : Point 2) : sqLength (a • x) = a ^ 2 * sqLength x := by
  simp only [sqLength, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- A special conformal map changes squared length by one power of its denominator. -/
theorem sqLength_specialMap {b x : Point 2} (hx : 0 < specialDenom b x) :
    sqLength (specialMap b x) = sqLength x / specialDenom b x := by
  have hn : sqLength (x - sqLength x • b) = sqLength x * specialDenom b x := by
    simp only [sqLength, specialDenom, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm x b]
    ring
  rw [specialMap, sqLength_smul, hn]
  field_simp

theorem specialDenom_neg_specialMap {b x : Point 2} (hx : 0 < specialDenom b x) :
    specialDenom (-b) (specialMap b x) = (specialDenom b x)⁻¹ := by
  rw [specialDenom, sqLength_specialMap hx]
  simp only [specialMap, neg_dotProduct, dotProduct_neg, neg_neg,
    dotProduct_smul, dotProduct_sub, smul_eq_mul, sqLength]
  field_simp
  simp only [specialDenom, sqLength]
  ring

theorem specialMap_neg_specialMap {b x : Point 2} (hx : 0 < specialDenom b x) :
    specialMap (-b) (specialMap b x) = x := by
  rw [specialMap, specialDenom_neg_specialMap hx, sqLength_specialMap hx, inv_inv]
  funext i
  simp only [specialMap, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  field_simp
  ring

/-- Distinct finite insertion points remain distinct along a pole-free path. -/
theorem specialMap_injective {b x y : Point 2} (hx : 0 < specialDenom b x)
    (hy : 0 < specialDenom b y) (he : specialMap b x = specialMap b y) : x = y := by
  rw [← specialMap_neg_specialMap hx, ← specialMap_neg_specialMap hy, he]

end UniqueCFT
end
