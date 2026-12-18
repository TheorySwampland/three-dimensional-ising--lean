module

public import StressTensor.ThreePoint.Weight

/-! In coordinates inverted around the stress point, a simultaneous finite
translation of the magnetic pair preserves the reduced three-point function.
The factorization keeps the stress at a finite point through every step. -/

@[expose] public section
noncomputable section
namespace StressTensor.ThreePoint

open QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open UniqueCFT.Radial.Factor (point point_sq points)

variable {Δ : ℝ} {K : MixedKernel} {u v w b x y : Point 2}

private theorem inv_ne (hx : x ≠ 0) : Kelvin.inv x ≠ 0 := mt Kelvin.inv_eq_zero.mp hx

private theorem point_as_similarity (hb : b ≠ 0) (x : Point 2) :
    sqLength b • (inversionMatrix b).mulVec x + b = point b x := by
  have h := sqLength_pos hb
  rw [reflection_apply, radius_sq, point]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

private theorem point_injective (hb : b ≠ 0) : Function.Injective (point b) := by
  intro x y he
  rw [← point_as_similarity hb, ← point_as_similarity hb] at he
  have h := smul_right_injective (Point 2) (sqLength_pos hb).ne' (add_right_cancel he)
  have ht := congrArg (inversionMatrix b).transpose.mulVec h
  simpa only [Matrix.mulVec_mulVec, reflection_orthogonal hb, Matrix.one_mulVec] using ht

private theorem point_zero (b : Point 2) : point b 0 = b := by simp [point]

private theorem point_ne (hb : b ≠ 0) (hx : x ≠ Kelvin.inv b) : point b x ≠ 0 := by
  have h : 0 < sqLength (point b x) := by
    rw [point_sq]
    exact mul_pos (sqLength_pos hb) (Radial.Factor.positive hb hx)
  intro he
  simp [he, sqLength] at h

private theorem point_shift (hb : b ≠ 0) (hx : x ≠ Kelvin.inv b) (hz : x ≠ 0) :
    Kelvin.inv (point b x) - Kelvin.inv b = Kelvin.inv (Kelvin.inv x - b) := by
  rw [← points hb hx hz, Kelvin.inv_inv]

/-- Translate the inverted points by -b, provided neither endpoint hits
the excluded point. No restriction on the segment joining the endpoints. -/
theorem shift (hP : IsPrimary Δ K) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    (hvb : v ≠ b) (hwb : w ≠ b) (A : Tensor) :
    reduced Δ K 0 (Kelvin.inv (v - b)) (Kelvin.inv (w - b)) A =
      reduced Δ K 0 (Kelvin.inv v) (Kelvin.inv w) A := by
  by_cases hb : b = 0
  · simp [hb]
  have hx := inv_ne hv
  have hy := inv_ne hw
  have hxy := Kelvin.inv_bijective.1.ne hvw
  have hxb := Kelvin.inv_bijective.1.ne hvb
  have hyb := Kelvin.inv_bijective.1.ne hwb
  have hu₁ : b ≠ point b (Kelvin.inv v) := by
    simpa only [point_zero] using (point_injective hb).ne hx.symm
  have hu₂ : b ≠ point b (Kelvin.inv w) := by
    simpa only [point_zero] using (point_injective hb).ne hy.symm
  have hp := (point_injective hb).ne hxy
  have hs := reduced_similarity hP hx.symm hy.symm hxy (reflection_orthogonal hb)
    (sqLength_pos hb) b A
  rw [point_as_similarity hb, point_zero, point_as_similarity hb, point_as_similarity hb] at hs
  have hi := reduced_inversion hP hu₁ hu₂ hp hb (point_ne hb hxb) (point_ne hb hyb)
    (transform (inversionMatrix b) A)
  rw [reflection_transform hb] at hi
  have ht := reduced_translate hP (Kelvin.inv_bijective.1.ne hu₁)
    (Kelvin.inv_bijective.1.ne hu₂) (Kelvin.inv_bijective.1.ne hp) (Kelvin.inv b) A
  rw [sub_self, point_shift hb hxb hx, point_shift hb hyb hy, Kelvin.inv_inv, Kelvin.inv_inv] at ht
  exact ht.trans (hi.trans hs)

/-- Standard pair with inverted displacement w, chosen at 2w and w.
This choice does not involve a fictitious insertion at infinity. -/
def along (Δ : ℝ) (K : MixedKernel) (w : Point 2) (A : Tensor) : ℝ :=
  reduced Δ K 0 (Kelvin.inv (w + w)) (Kelvin.inv w) A

theorem double_ne (hw : w ≠ 0) : w + w ≠ 0 := by
  rw [← two_smul ℝ w]
  exact smul_ne_zero (by norm_num) hw

theorem double_distinct (hw : w ≠ 0) : w + w ≠ w := by
  simpa only [add_zero] using (add_left_cancel_iff (a := w) (b := w) (c := 0)).not.mpr hw

theorem reduce_pair (hP : IsPrimary Δ K) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    (A : Tensor) :
    reduced Δ K 0 (Kelvin.inv v) (Kelvin.inv w) A = along Δ K (v - w) A := by
  let b := w - (v - w)
  have he : w - b = v - w := sub_sub_cancel w (v - w)
  have hf : v - b = (v - w) + (v - w) := by unfold b; abel
  have hn := sub_ne_zero.mpr hvw
  have hwb : w ≠ b := sub_ne_zero.mp (by rw [he]; exact hn)
  have hvb : v ≠ b := sub_ne_zero.mp (by rw [hf]; exact double_ne hn)
  rw [← shift hP hv hw hvw hvb hwb A, hf, he, along]

theorem reduce_triple (hP : IsPrimary Δ K) (hux : u ≠ x) (huy : u ≠ y)
    (hxy : x ≠ y) (A : Tensor) :
    reduced Δ K u x y A =
      along Δ K (Kelvin.inv (x - u) - Kelvin.inv (y - u)) A := by
  have hx := sub_ne_zero.mpr hux.symm
  have hy := sub_ne_zero.mpr huy.symm
  have hd : x - u ≠ y - u := fun he => hxy (sub_left_inj.mp he)
  have h := reduce_pair hP (inv_ne hx) (inv_ne hy)
    (Kelvin.inv_bijective.1.ne hd) A
  rw [Kelvin.inv_inv, Kelvin.inv_inv] at h
  rw [← reduced_translate hP hux huy hxy u A, sub_self, h]

theorem along_separated (hw : w ≠ 0) :
    IsSeparated ![(0 : Point 2)] ![Kelvin.inv (w + w), Kelvin.inv w] :=
  separated_triple (inv_ne (double_ne hw)).symm
    (inv_ne hw).symm (Kelvin.inv_bijective.1.ne (double_distinct hw))

private theorem inv_similarity {Q : Tensor} {r : ℝ} (hQ : Q.transpose * Q = 1)
    (hr : 0 < r) (z : Point 2) :
    Kelvin.inv (r • Q.mulVec z) = r⁻¹ • Q.mulVec (Kelvin.inv z) := by
  rw [Kelvin.inv, Kelvin.inv, scaled_radius hr, radius_mulVec hQ, Matrix.mulVec_smul,
    smul_smul, smul_smul]
  congr 1
  field_simp

theorem along_similarity (hP : IsPrimary Δ K) (hw : w ≠ 0) {Q : Tensor} {r : ℝ}
    (hQ : Q.transpose * Q = 1) (hr : 0 < r) (A : Tensor) :
    along Δ K (r • Q.mulVec w) (transform Q A) = along Δ K w A := by
  have hs := reduced_similarity hP (inv_ne (double_ne hw)).symm
    (inv_ne hw).symm (Kelvin.inv_bijective.1.ne (double_distinct hw))
    hQ (inv_pos.mpr hr) 0 A
  rw [along, ← smul_add, ← Matrix.mulVec_add, inv_similarity hQ hr,
    inv_similarity hQ hr, along]
  simpa only [Matrix.mulVec_zero, smul_zero, add_zero] using hs

end StressTensor.ThreePoint
end
