module

public import UniqueCFT.Conformal.Radial.TurnKernel
import StressTensor.Unitarity.Gram.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact level-one inner products of radial primary descendants. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open Filter Real QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {u v X : Space μ} {i j : Fin 3}

private theorem centered_pair (hu : Primary hμ hcf.1 d u) (hv : Primary hμ hcf.1 d v)
    {x y : Point 2} (hx : radius x < 1) (hy : radius y < 1) :
    ⟪fieldAt hμ hcf.1 d u x - u, fieldAt hμ hcf.1 d v y - v⟫ =
      ⟪fieldAt hμ hcf.1 d u x, fieldAt hμ hcf.1 d v y⟫ - ⟪u, v⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, Primary.pair hμ hcf hu hv.mode hy,
    sub_self, sub_zero, real_inner_comm v (fieldAt hμ hcf.1 d u x),
    Primary.pair hμ hcf hv hu.mode hx, real_inner_comm u v]

private theorem small_radius : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 / 4 :=
  (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num)))

theorem diagonal (hu : Primary hμ hcf.1 d u) (i : Fin 3) :
    ‖descendant hμ hcf.1 d (axis i) u‖ ^ 2 = 2 * d * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hi := fieldAt_line_deriv hμ hcf hu.mode (axis i)
  refine Gram.pairing_slope hi hi (Gram.radial_derivative d (‖u‖ ^ 2)) ?_
  filter_upwards [small_radius] with r hr
  have hx := (radius_axis_smul i hr.1).trans_lt (show r < 1 by linarith only [hr.2])
  simp only [zero_smul, fieldAt_zero, centered_pair hμ hcf hu hu hx hx,
    real_inner_self_eq_norm_sq, primary_diagonal hμ hcf hu i hr.1 hr.2,
    sub_zero, one_pow, Real.one_rpow, one_mul]

/-- Polarization identifies the entire same-axis block of the Gram matrix. -/
theorem diagonal_inner (hu : Primary hμ hcf.1 d u) (hv : Primary hμ hcf.1 d v) (i : Fin 3) :
    ⟪descendant hμ hcf.1 d (axis i) u, descendant hμ hcf.1 d (axis i) v⟫ =
      2 * d * ⟪u, v⟫ := by
  have hsum : descendant hμ hcf.1 d (axis i) (u + v) =
      descendant hμ hcf.1 d (axis i) u + descendant hμ hcf.1 d (axis i) v := by
    refine HasDerivAt.deriv ?_
    refine ((fieldAt_line_deriv hμ hcf hu.mode (axis i)).fun_add
      (fieldAt_line_deriv hμ hcf hv.mode (axis i))).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun t => by simp only [fieldAt, map_add, smul_add]
  have h := diagonal hμ hcf (Primary.add hμ hu hv) i
  rw [hsum, norm_add_sq_real, norm_add_sq_real, diagonal hμ hcf hu, diagonal hμ hcf hv] at h
  linarith only [h]

/-- The action uses half the physical angle. For distinct axes the
radial scalar weight has zero derivative at squared separation zero. -/
theorem transverse (hu : Primary hμ hcf.1 d u) (hv : Primary hμ hcf.1 d v)
    (hij : i ≠ j) (hX : HasDerivAt (fun a => turn hμ i j a v) ((2 : ℝ) • X) 0) :
    ⟪descendant hμ hcf.1 d (axis i) u, descendant hμ hcf.1 d (axis j) v⟫ = 2 * ⟪u, X⟫ := by
  refine Gram.pairing_slope (fieldAt_line_deriv hμ hcf hu.mode (axis i))
    (fieldAt_line_deriv hμ hcf hv.mode (axis j)) (Gram.turn_derivative d u hX) ?_
  filter_upwards [small_radius] with r hr
  have hr' : r < 1 := by linarith only [hr.2]
  have hx := (radius_axis_smul i hr.1).trans_lt hr'
  have hy := (radius_axis_smul j hr.1).trans_lt hr'
  simp only [zero_smul, fieldAt_zero, centered_pair hμ hcf hu hv hx hy,
    primary_transverse hμ hcf hu hv hij hr.1 hr.2 (tan_arctan (r ^ 2)),
    zero_pow (by decide : 2 ≠ 0), add_zero, arctan_zero, turn_zero, Real.one_rpow, one_mul]

end StressTensor.Unitarity
end
