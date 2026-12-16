module

public import UniqueCFT.Conformal.Deformation.Estimate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Directional formula for the spatial derivative of the magnetic
weight. The coefficient is the same recentering numerator that appears
in the orthogonal frame estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation Tiling

variable {b c x z : Point 2} {R Δ : ℝ}

theorem denom_derivative_apply (b x v : Point 2) :
    fderiv ℝ (specialDenom b) x v = -2 * ((b - sqLength b • x) ⬝ᵥ v) := by
  have hd : DifferentiableAt ℝ (specialDenom b) x := by
    unfold specialDenom sqLength dotProduct
    fun_prop
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hd' : HasFDerivAt (specialDenom b) (fderiv ℝ (specialDenom b) x)
      (x + (0 : ℝ) • v) := by simpa using hd.hasFDerivAt
  have he : (fun t : ℝ => specialDenom b (x + t • v)) =
      fun t => specialDenom b x + t * (-2 * ((b - sqLength b • x) ⬝ᵥ v)) +
        t ^ 2 * (sqLength b * sqLength v) := by
    funext t
    simp only [specialDenom, sqLength, dotProduct_add, add_dotProduct, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm v x]
    ring
  have hh := HasFDerivAt.comp_hasDerivAt (l := specialDenom b)
    (l' := fderiv ℝ (specialDenom b) x) (f := fun t : ℝ => x + t • v) 0 hd' hline
  apply hh.unique
  rw [Function.comp_def, he]
  have ht := hasDerivAt_id' (0 : ℝ)
  apply (((ht.mul_const _).const_add _).add ((ht.pow 2).mul_const _)).congr_deriv
  norm_num

theorem weight_derivative_apply (hx : ‖x‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16)
    (Δ : ℝ) (v : Point 2) :
    fderiv ℝ (fun y => specialDenom b y ^ (-Δ)) x v =
      2 * Δ * ((specialDenom b x ^ (-Δ) * (specialDenom b x)⁻¹) *
        ((b - sqLength b • x) ⬝ᵥ v)) := by
  have hd : DifferentiableAt ℝ (specialDenom b) x := by
    unfold specialDenom sqLength dotProduct
    fun_prop
  have hp := denom_pos hx hb
  rw [(hd.hasFDerivAt.rpow_const (p := -Δ) (Or.inl hp.ne')).fderiv,
    smul_apply, smul_eq_mul, denom_derivative_apply, Real.rpow_sub_one hp.ne']
  ring

theorem centered_weight_fderiv (hx : ‖x - z‖ ≤ R) (hb : ‖b‖ * R ≤ 1 / 16) (Δ : ℝ) :
    fderiv ℝ (fun y => centeredDenom z b y ^ (-Δ)) x =
      fderiv ℝ (fun y => specialDenom b y ^ (-Δ)) (x - z) := by
  have h := (contDiffAt_weight hx hb Δ).differentiableAt one_ne_zero
  exact (h.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)).fderiv

end UniqueCFT.Observation.Deformation
end
