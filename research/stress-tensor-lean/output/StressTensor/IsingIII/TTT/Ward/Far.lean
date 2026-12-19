module

public import StressTensor.IsingIII.TTT.Direction

/-! The distant stress in a chart centered at the marked origin.
The inverse distance is allowed to vanish in the chart expression. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Ward

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

/-- A finite expression for the reading rescaled by the sixth power
of the distance to the spectator. -/
def far (K : Kernel) (t : ℝ) (u : Point 2) (A B : Tensor) : ℝ :=
  angular K (t • pole - Kelvin.inv u) (transform (inversionMatrix u) A) B B /
    ((4 * Real.pi) ^ 3 * (radius (t • u - pole) * radius u) ^ 3)

open StressTensor.ThreePoint (scaled_radius)

variable {K : Kernel} {t : ℝ} {u : Point 2}

private theorem shift_to_angular (h : IsAdmissible K) {v w : Point 2}
    (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) (A B C : Tensor) :
    pair K v w A B C = angular K (w - v) A B C := by
  let b := v - (w - v)
  have hvb : v - b = w - v := sub_sub_cancel _ _
  have hwb : w - b = (2 : ℝ) • (w - v) := by unfold b; rw [two_smul]; abel
  have hd := sub_ne_zero.mpr hvw.symm
  have h₁ : v ≠ b := sub_ne_zero.mp (by rw [hvb]; exact hd)
  have h₂ : w ≠ b := sub_ne_zero.mp (by rw [hwb]; exact smul_ne_zero two_ne_zero hd)
  rw [← pair_shift h hv hw hvw h₁ h₂, hvb, hwb, angular]

private theorem swap_tail {E : Type*} (x y z : E) :
    ![x, y, z] ∘ Equiv.swap 1 2 = ![x, z, y] := by
  funext i
  fin_cases i <;> norm_num [Equiv.swap_apply_def]

private theorem far_weight (ht : 0 < t) (u : Point 2) :
    weight u (t⁻¹ • pole) 0 =
      (4 * Real.pi) ^ 3 * (radius (t • u - pole) * radius u) ^ 3 * (t⁻¹) ^ 6 := by
  have he : u - t⁻¹ • pole = t⁻¹ • (t • u - pole) := by
    rw [smul_sub, inv_smul_smul₀ ht.ne']
  rw [weight, he, sub_zero, sub_zero, scaled_radius (inv_pos.mpr ht),
    scaled_radius (inv_pos.mpr ht), pole_radius]
  ring

/-- Bring a spectator at positive inverse distance into a fixed finite
chart. Its reflected test cancels the reflection from inversion. -/
theorem far_eq (h : IsAdmissible K) (ht : 0 < t) (hu : u ≠ 0)
    (hne : u ≠ t⁻¹ • pole) (A B : Tensor) :
    (t⁻¹) ^ 6 * K ![u, 0, t⁻¹ • pole] ![A, B, transform (inversionMatrix pole) B] =
      far K t u A B := by
  have hy := smul_ne_zero (inv_ne_zero ht.ne') pole_ne
  have hi : Kelvin.inv (t⁻¹ • pole) = t • pole := by
    rw [Kelvin.inv, scaled_radius (inv_pos.mpr ht), pole_radius, smul_smul]
    congr 1
    field_simp
  have he := to_pair h hne hu hy A (transform (inversionMatrix pole) B) B
  rw [sub_zero, sub_zero, shift_to_angular h (inv_ne hu) (inv_ne hy)
    (Kelvin.inv_bijective.1.ne hne), hi, reflection_scale (inv_ne_zero ht.ne'),
    reflection_transform pole_ne, reduced] at he
  have hp := h.permute _ (injective_triple hu hne hy.symm)
    ![A, B, transform (inversionMatrix pole) B] (Equiv.swap 1 2)
  rw [swap_tail, swap_tail] at hp
  have hw := (weight_pos hne hu hy).ne'
  rw [far_weight ht] at hw
  rw [far, eq_div_iff (left_ne_zero_of_mul hw), ← he, far_weight ht, hp]
  ring

end StressTensor.IsingIII.TTT.Ward
end
