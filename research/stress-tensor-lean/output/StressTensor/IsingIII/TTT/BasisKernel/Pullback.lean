module

public import StressTensor.IsingIII.TTT.BasisKernel.Edge
public import StressTensor.IsingIII.TTT.BasisKernel.Homogeneous
public import StressTensor.IsingIII.TTT.BasisKernel.Kelvin
public import StressTensor.IsingIII.TTT.BasisKernel.Pole

/-! Inversion about the last insertion sends the remaining two tests
to the homogeneous profile. Local covariance of the divergence gives
the middle-slot conservation law at every separated finite triple. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

open Filter UniqueCFT
open scoped Topology

variable {u x y : Point 2}

/-- Conservation with one insertion at infinity in any nonzero direction. -/
theorem profile_div (p q : ℝ) (hz : x ≠ 0) : TransverseAt p q x :=
  profile_transfer (profile_pole p q) hz

private theorem weight_chart (huy : u ≠ y) (hxy : x ≠ y) :
    weight u x y = (4 * Real.pi) ^ 3 * radius (u - y) ^ 6 * radius (displacement u x y) ^ 3 *
      radius (x - y) ^ 6 := by
  have hx := sub_ne_zero.mpr hxy
  have hu := sub_ne_zero.mpr huy
  rw [weight, displacement, Kelvin.inv, Kelvin.inv, radius_sub_inversion hx hu,
    sub_sub_sub_cancel_right, radius_rev x u]
  have hx' := radius_pos_of_ne _ hx
  have hu' := radius_pos_of_ne _ hu
  field_simp

theorem value_profile (p q : ℝ) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) (A B C : Tensor) :
    value p q u x y A B C =
      ((4 * Real.pi) ^ 3 * radius (u - y) ^ 6)⁻¹ *
        profile p q (transform (inversionMatrix (u - y)) A) C (displacement u x y)
          (transform (inversionMatrix (x - y)) B) / radius (x - y) ^ 6 := by
  rw [value, loop_eq hux huy hxy, weight_chart huy hxy, profile]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem translate_diff (f : Point 2 → ℝ) (x a : Point 2)
    (hf : DifferentiableAt ℝ f (x + a)) : DifferentiableAt ℝ (fun z => f (z + a)) x :=
  ((hasFDerivAt_comp_add_right a).mpr hf.hasFDerivAt).differentiableAt

private theorem shifted_profile (p q : ℝ) (A C : Tensor) (a w : Point 2)
    (hn : w + a ≠ 0) (b : Fin 3) :
    (∑ d : Fin 3, fderiv ℝ (fun z => profileSlot p q A C (z + a) (single d b 1))
      w (Pi.single d 1)) = 0 := by
  simp only [profileSlot_apply]
  refine Eq.trans (Finset.sum_congr rfl ?_) (profile_div p q hn A C b)
  intro d _
  rw [fderiv_comp_add_right (f := fun z => profile p q A C z (single d b 1))]

/-- The inversion law for the divergence is applied only in a neighborhood
of the differentiated insertion, away from the other two points. -/
theorem value_div (p q : ℝ) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (A C : Tensor) (b : Fin 3) :
    (∑ d : Fin 3, fderiv ℝ (fun z => value p q u z y A (single d b 1) C)
      x (Pi.single d 1)) = 0 := by
  let F (z : Point 2) (B : Tensor) := value p q u (z + y) y A B C
  let P := transform (inversionMatrix (u - y)) A
  let a := -Kelvin.inv (u - y)
  let G (z : Point 2) := profileSlot p q P C (z + a)
  have hn : Kelvin.inv (x - y) + a ≠ 0 := displacement_ne hux
  have hc : ((4 * Real.pi) ^ 3 * radius (u - y) ^ 6)⁻¹ ≠ 0 := by
    have hp := radius_pos_of_ne _ (sub_ne_zero.mpr huy)
    positivity
  suffices (∑ d : Fin 3, fderiv ℝ (fun z => F z (single d b 1)) (x - y)
      (Pi.single d 1)) = 0 by
    refine Eq.trans (Finset.sum_congr rfl ?_) this
    intro d _
    dsimp only [F]
    rw [fderiv_comp_add_right (f := fun z => value p q u z y A (single d b 1) C), sub_add_cancel]
  apply kelvin_div (G := G) (sub_ne_zero.mpr hxy) hc
  · intro B
    apply translate_diff (fun z => value p q u z y A B C)
    rw [sub_add_cancel]
    exact value_diff_middle p q A B C hux huy hxy
  · intro B
    simp only [G, profileSlot_apply]
    exact translate_diff (fun z => profile p q P C z B) _ _
      ((profile_smooth _ _ _ _ _ hn).differentiableAt (by simp))
  · intro B
    simp only [G, profileSlot_apply, profile, shape_middle_transpose]
  · simp only [G, profileSlot_apply, profile, shape_middle_one, zero_div]
  · filter_upwards [eventually_ne_nhds (sub_ne_zero.mpr hxy),
      eventually_ne_nhds (sub_left_inj.not.mpr hux.symm : x - y ≠ u - y)] with z hz hu B
    have h₁ : u ≠ z + y := fun e => hu (by rw [e, add_sub_cancel_right])
    have h₂ : z + y ≠ y := by simpa using hz
    dsimp only [F, G]
    rw [value_profile p q h₁ huy h₂, profileSlot_apply, displacement, add_sub_cancel_right]
    rfl
  · exact shifted_profile p q P C a _ hn

end StressTensor.IsingIII.TTT.BasisKernel
end
