module

public import UniqueCFT.Conformal.Deformation.Derivative
public import UniqueCFT.Conformal.Deformation.Weight
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! First-order control on the whole working ball. In both the global
and centered maps the displacement is quadratic in its radius, whereas
the derivative and magnetic weight have only a linear loss. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation Tiling

variable {b c x z : Point 2} {R Δ : ℝ}

theorem contDiffAt_map (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    ContDiffAt ℝ 1 (specialMap b) x := by
  have hd : ContDiffAt ℝ 1 (specialDenom b) x := by
    unfold specialDenom sqLength dotProduct
    fun_prop
  exact (hd.inv (denom_pos hx hb).ne').smul (by unfold sqLength dotProduct; fun_prop)

theorem contDiffAt_weight (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) (Δ : ℝ) :
    ContDiffAt ℝ 1 (fun y => specialDenom b y ^ (-Δ)) x := by
  have hd : ContDiffAt ℝ 1 (specialDenom b) x := by
    unfold specialDenom sqLength dotProduct
    fun_prop
  exact hd.rpow_const_of_ne (denom_pos hx hb).ne'

theorem centered_contDiffAt_map (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    ContDiffAt ℝ 1 (centeredMap z b) x :=
  contDiffAt_const.add ((contDiffAt_map hx hb).comp x (contDiffAt_id.sub contDiffAt_const))

theorem centered_contDiffAt_weight (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) (Δ : ℝ) :
    ContDiffAt ℝ 1 (fun y => centeredDenom z b y ^ (-Δ)) x :=
  (contDiffAt_weight hx hb Δ).comp x (contDiffAt_id.sub contDiffAt_const)

theorem fderiv_sub_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) :
    ‖fderiv ℝ (specialMap b) x - fderiv ℝ (specialMap c) x‖ ≤ 300 * R * ‖b - c‖ := by
  rw [(hasFDerivAt hx hb).fderiv, (hasFDerivAt hx hc).fderiv]
  exact derivative_sub_le hx hb hc

theorem centered_fderiv_sub_le (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (hc : ‖c‖ * R ≤ 1 / 16) :
    ‖fderiv ℝ (centeredMap z b) x - fderiv ℝ (centeredMap z c) x‖ ≤
      300 * R * ‖b - c‖ := by
  rw [(centered_hasFDerivAt hx hb).fderiv, (centered_hasFDerivAt hx hc).fderiv]
  exact centered_derivative_sub_le hx hb hc

theorem fderiv_id_le (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    ‖fderiv ℝ (specialMap b) x - ContinuousLinearMap.id ℝ (Point 2)‖ ≤ 300 * R * ‖b‖ := by
  rw [(hasFDerivAt hx hb).fderiv]
  exact derivative_id_le hx hb

theorem centered_fderiv_id_le (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) :
    ‖fderiv ℝ (centeredMap z b) x - ContinuousLinearMap.id ℝ (Point 2)‖ ≤ 300 * R * ‖b‖ := by
  rw [(centered_hasFDerivAt hx hb).fderiv]
  exact centered_derivative_id_le hx hb

end UniqueCFT.Observation.Deformation
end
