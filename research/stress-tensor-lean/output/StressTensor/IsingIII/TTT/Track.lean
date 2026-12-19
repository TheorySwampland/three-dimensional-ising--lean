module

public import StressTensor.IsingIII.TTT.Linear

/-! Moving the middle insertion off the reference triple. In each
transverse direction the two end frames rotate inversely and the middle
frame is unchanged. Longitudinal motion changes only the scalar weight. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Filter Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open scoped Topology

variable {K : Kernel}

/-- Orthogonal transport of the left polarization for middle displacement
along the coordinate direction `d`. Its transpose acts on the right. -/
def spin (d : Fin 3) (t : ℝ) : Tensor :=
  inversionMatrix (t • (Pi.single d 1 : Point 2) - pole) * inversionMatrix pole

private theorem inv_pole_smul {r : ℝ} (hr : r ≠ 0) :
    Kelvin.inv (r • pole) = r⁻¹ • pole := by
  rw [Kelvin.inv, radius_sq, sqLength_smul, ← radius_sq, pole_radius, smul_smul]
  congr 1
  field_simp

private theorem diff_pole : -pole - pole = (-2 : ℝ) • pole := by
  rw [neg_smul, two_smul]
  abel

private theorem equator_frame {z : Point 2} (hz : z 2 = 0) :
    (1 / 2 : ℝ) • (inversionMatrix (z - pole)).mulVec pole = displacement (-pole) z pole := by
  have hd : (z - pole) ⬝ᵥ pole = -1 := by
    simp [pole, dotProduct_single, hz]
  rw [displacement, diff_pole, inv_pole_smul (by norm_num : (-2 : ℝ) ≠ 0),
    reflection_apply, hd, Kelvin.inv]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Transverse motion is represented by opposite changes of frame at the
fixed endpoints. The identity holds on the whole transverse line. -/
theorem track_transverse (h : IsAdmissible K) {d : Fin 3} (hd : d ≠ 2) (A B C : Tensor) :
    ∀ᶠ t : ℝ in 𝓝 0, reduced K (-pole) (t • (Pi.single d 1 : Point 2)) pole A B C =
      axial K (transform (spin d t) A) B (transform (spin d t).transpose C) := by
  refine Eventually.of_forall fun t => ?_
  let z := t • (Pi.single d 1 : Point 2)
  have hz : z 2 = 0 := by simp [z, hd.symm]
  have hl : -pole ≠ z := by
    intro he
    simpa [pole, hz] using congrFun he 2
  have hr : z ≠ pole := by
    intro he
    simpa [pole, hz] using congrFun he 2
  have hn := sub_ne_zero.mpr hr
  rw [reduced_frame h hl pole_opposite hr (reflection_orthogonal hn)
    (by norm_num : (0 : ℝ) < 1 / 2) (equator_frame hz)]
  simp only [carry, carryLast, spin, diff_pole, reflection_scale (by norm_num : (-2 : ℝ) ≠ 0),
    transpose_mul, reflection_symm, reflection_transform hn, transform_comp, z]

private theorem meridian_frame {t : ℝ} (ht : t < 1) :
    ((1 + t) / (2 * (1 - t))) • (inversionMatrix pole).mulVec pole =
      displacement (-pole) (t • pole) pole := by
  have hs : t • pole - pole = (t - 1) • pole := by rw [sub_smul, one_smul]
  have hn : t - 1 ≠ 0 := sub_ne_zero.mpr ht.ne
  rw [displacement, diff_pole, inv_pole_smul (by norm_num : (-2 : ℝ) ≠ 0), hs,
    inv_pole_smul hn, reflection_apply, ← radius_sq_eq_dotProduct, pole_radius]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hp := sub_pos.mpr ht
  field_simp
  ring

/-- On the segment between the fixed ends, longitudinal motion does not
change the normalized value. -/
theorem track_longitudinal (h : IsAdmissible K) (A B C : Tensor) :
    ∀ᶠ t : ℝ in 𝓝 0, reduced K (-pole) (t • pole) pole A B C = axial K A B C := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with t ht
  have hl : -pole ≠ t • pole := by
    simpa only [neg_smul, one_smul] using (smul_left_injective ℝ pole_ne).ne ht.1.ne
  have hr : t • pole ≠ pole := by
    simpa only [one_smul] using (smul_left_injective ℝ pole_ne).ne ht.2.ne
  have hp : 0 < (1 + t) / (2 * (1 - t)) :=
    div_pos (by linarith only [ht.1]) (mul_pos zero_lt_two (sub_pos.mpr ht.2))
  have hs : t • pole - pole = (t - 1) • pole := by rw [sub_smul, one_smul]
  have hn : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
  rw [reduced_frame h hl pole_opposite hr (reflection_orthogonal pole_ne) hp (meridian_frame ht.2)]
  simp only [carry, carryLast, diff_pole, hs, reflection_scale (by norm_num : (-2 : ℝ) ≠ 0),
    reflection_scale hn, reflection_symm, reflection_transform pole_ne]

end StressTensor.IsingIII.TTT
end
