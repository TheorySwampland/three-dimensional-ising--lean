module

public import StressTensor.Shear.Matrix.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Changing one of the spherical cuts without crossing a test leaves
its matrix element invariant. The state at infinity carries the opposite
power to the one at the origin. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ r R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {x y u : Space μ} {z : Point 2} {F : Ambient μ}

theorem point_pair (hu : Mode hcf.1 Δ u) (hr : 0 < r) (hb : r ≤ R)
    (hF : F ∈ localSpace μ (outsideAt z R)) :
    ⟪point hμ hcf.1 u z r,F⟫ = ⟪point hμ hcf.1 u z R,F⟫ := by
  have hR := hr.trans_le hb
  have hq := div_pos hr hR
  have ht := neg_nonneg.mpr (Real.log_nonpos hq.le ((div_le_one hR).mpr hb))
  have hh := mode_exterior hμ hcf hu ht (unplace_outside hμ hcf.1 hR hF)
  rw [neg_neg,← Real.rpow_def_of_pos hq] at hh
  rw [← (place hμ hcf.1 z R).inner_map_map,place_unplace,place_move hμ hcf.1 hR hq,
    mul_div_cancel₀ r hR.ne',← (place hμ hcf.1 z R).inner_map_map u.val,place_unplace] at hh
  rw [point,point,real_inner_smul_left,real_inner_smul_left,hh,← mul_assoc,
    Real.div_rpow hr.le hR.le,div_eq_mul_inv,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr Δ).ne']

theorem insertion_pair (hx : Mode hcf.1 3 x) (hu : Mode hcf.1 Δ u)
    (hr : 0 < r) (hb : r ≤ R) (hF : F ∈ localSpace μ (outsideAt z R)) :
    ⟪insertion hμ hcf.1 x u z r,F⟫ = ⟪insertion hμ hcf.1 x u z R,F⟫ := by
  unfold insertion
  split
  · subst z
    rw [outsideAt_zero] at hF
    rw [← predict_inner _ hF,predict_profile hμ hcf hx hr hb]
  exact point_pair hμ hcf hu hr hb hF

theorem outer_pair_eq (hs : IsScaleCovariant μ Δ) (R : ℝ) (F : Ambient μ) (y : Space μ) :
    ⟪outer hs y R,F⟫ = R^3 * ⟪shell hs R F,y⟫ := by
  rw [outer,real_inner_smul_left,shell_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    move_inner,neg_neg,real_inner_comm]

include hμ in
theorem outer_pair (hy : Mode hcf.1 3 y) (hr : 0 < r) (hb : r ≤ R)
    (hF : F ∈ localSpace μ (inside r)) :
    ⟪outer hcf.1 y r,F⟫ = ⟪outer hcf.1 y R,F⟫ := by
  have hR := hr.trans_le hb
  have ht := sub_nonneg.mpr (Real.log_le_log hr hb)
  rw [outer_pair_eq,outer_pair_eq,shell_grow hμ hcf hr hb hF,S_symmetric hμ hcf,
    hy _ ht,real_inner_smul_right (shell hcf.1 r F) y,exponential_cube hr hR,← mul_assoc]
  congr 1
  field_simp

end StressTensor.Shear.Element
end
