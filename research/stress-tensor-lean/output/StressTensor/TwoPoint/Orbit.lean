module

public import StressTensor.TwoPoint.Pair
public import StressTensor.TwoPoint.Average

/-! The two-point stabilizer. Reflect x in the plane normal to the
reference axis and call the result y. Inversion of this equal-radius pair,
followed by an ordinary similarity, induces a common reflection on the
two arguments of the transported pairing. No limit at infinity is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.TwoPoint

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)

variable {K : MixedKernel} {Δ : ℝ}

private theorem equal_radius_pair (hp : IsPrimary Δ K) {x y : Point 2} (hx : x ≠ 0)
    (hy : radius y = radius x) (hxy : y = radius x ^ 2 • axis + x) (A B : Tensor) :
    pair K 0 axis (transform (inversionMatrix x) A) (transform (inversionMatrix y) B) =
      pair K 0 axis A B := by
  have hpos := radius_pos_of_ne x hx
  have hr := pow_pos hpos 2
  have hne : x ≠ y := by
    intro he
    have hz : radius x ^ 2 • axis = 0 := by
      apply add_right_cancel (b := x)
      rw [← hxy, zero_add, he]
    exact (smul_ne_zero hr.ne' axis_ne) hz
  have hy0 : y ≠ 0 := by
    intro he
    rw [he, show radius 0 = 0 by simp [radius]] at hy
    exact hpos.ne hy
  have hi : (radius x ^ 2)⁻¹ • y = (1 : ℝ) • axis + (radius x ^ 2)⁻¹ • x := by
    rw [hxy, smul_add, inv_smul_smul₀ hr.ne', one_smul]
  have ho : pair K x y A B = ((radius x ^ 2) ^ 6)⁻¹ * pair K 0 axis A B := by
    rw [hxy, pair_along_axis hp x hr]
  have h := pair_inversion hp hne hx hy0 A B
  rw [hy, hi, pair_along_axis hp _ zero_lt_one, one_pow, inv_one, one_mul, ho] at h
  rw [show radius x ^ 6 * radius x ^ 6 = (radius x ^ 2) ^ 6 by ring,
    mul_inv_cancel_left₀ (pow_ne_zero 6 hr.ne')] at h
  exact h

/-- The normal u−e simultaneously reflects the reference axis to u and
generates a symmetry of the transported two-point pairing. -/
theorem tangent_reflect (hp : IsPrimary Δ K) {u : Point 2} (hu : radius u = 1)
    (hne : u ≠ axis) :
    inversionMatrix (u - axis) *ᵥ axis = u ∧
    ∀ A B, tangentPair K (transform (inversionMatrix (u - axis)) A)
      (transform (inversionMatrix (u - axis)) B) = tangentPair K A B := by
  let x := u - axis
  have hzero : x ≠ 0 := sub_ne_zero.mpr hne
  have hr : radius x ^ 2 = -(2 * (axis ⬝ᵥ x)) := by
    simp only [x, radius_sq_eq_dotProduct, sub_dotProduct, dotProduct_sub,
      dotProduct_comm u axis, ← radius_sq_eq_dotProduct u, ← radius_sq_eq_dotProduct axis,
      axis_radius, hu]
    ring
  constructor
  · have ht : 2 / radius x ^ 2 * (x ⬝ᵥ axis) = -1 := by
      rw [dotProduct_comm x axis, div_mul_eq_mul_div, show 2 * (axis ⬝ᵥ x) = -(radius x ^ 2) by linarith only [hr],
        neg_div, div_self (pow_ne_zero 2 (radius_pos_of_ne x hzero).ne')]
    change inversionMatrix x *ᵥ axis = u
    rw [reflection_apply, ht, neg_one_smul, sub_neg_eq_add]
    exact add_sub_cancel _ _
  · intro A B
    let y := inversionMatrix axis *ᵥ x
    have hQ := reflection_orthogonal axis_ne
    have hy : radius y = radius x := radius_mulVec hQ x
    have hxy : y = radius x ^ 2 • axis + x := by
      rw [hr, neg_smul, add_comm, ← sub_eq_add_neg]
      unfold y
      rw [reflection_apply, axis_radius, one_pow, div_one]
    have h := equal_radius_pair hp hzero hy hxy A (transform (inversionMatrix axis) B)
    rw [show inversionMatrix y = inversionMatrix (inversionMatrix axis *ᵥ x) from rfl,
      reflection_transport hQ] at h
    exact h

def coefficient (K : MixedKernel) : ℝ :=
  tangentPair K (vecMulVec axis axis) (diagonal ![2, -1, -1]) / 2

/-- The longitudinal component determines the normalization in the fixed
axis frame. The trace restriction on the second matrix alone suffices. -/
theorem axis_pair (hp : IsPrimary Δ K) (B : Tensor) (hB : B.trace = 0) :
    tangentPair K (vecMulVec axis axis) B = coefficient K * B 0 0 := by
  apply axis_evaluation (tangentPair K (vecMulVec axis axis)) _ _ _ B hB
  · intro C D
    simp only [tangentPair, transform, Matrix.mul_add, Matrix.add_mul, pair_add_right]
  · intro c C
    simp only [tangentPair, transform, Matrix.mul_smul, Matrix.smul_mul, pair_smul_right]
  intro Q hQ hx C
  have h := tangent_stabilizer hp hQ hx (vecMulVec axis axis) C
  rw [transform_dyad, hx] at h
  exact h

private theorem contract_axis (B : Tensor) : contract (vecMulVec axis axis) B = B 0 0 := by
  simp [contract, axis, Fin.sum_univ_succ, vecMulVec_apply]

/-- The axis computation extends to every unit dyad, including both axial
directions, by a reflection coming from inversion of a separated pair. -/
theorem unit_pair (hp : IsPrimary Δ K) {u : Point 2} (hu : radius u = 1)
    (B : Tensor) (hB : B.trace = 0) :
    tangentPair K (vecMulVec u u) B = coefficient K * contract (vecMulVec u u) B := by
  by_cases he : u = axis
  · subst u
    rw [axis_pair hp B hB, contract_axis]
  obtain ⟨hx, h⟩ := tangent_reflect hp hu he
  have hz := sub_ne_zero.mpr he
  have hQ := reflection_orthogonal hz
  have htr := (transform_trace hQ B).trans hB
  have hs := h (vecMulVec axis axis) (transform (inversionMatrix (u - axis)) B)
  have hc := contract_transform hQ (vecMulVec axis axis) (transform (inversionMatrix (u - axis)) B)
  rw [transform_dyad, hx, reflection_transform hz] at hs hc
  rw [hs, hc, axis_pair hp _ htr, contract_axis]

end StressTensor.TwoPoint
end
