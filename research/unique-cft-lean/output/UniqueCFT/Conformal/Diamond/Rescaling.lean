module

public import UniqueCFT.Conformal.Diamond.Reading
import Mathlib.Tactic.Module

/-! Covariance of the diamond translation formula under unit changes.
The isometric part of the dilation and any scalar field weight are
absorbed into a single real-linear map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Reading

open QFTInfra.Foundation

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (r : Reading E) (T : E →ₗ[ℝ] F) {h L : ℝ}

/-- Dilate the spacetime window by h and act by T on values. -/
def rescale (h : ℝ) : Reading F where
  K x a := T (r.K (h⁻¹ • x) (h⁻¹ • a))
  D := T r.D
  P := h⁻¹ • T.comp r.P
  B j := T (r.B j)

theorem centered_rescale (h R : ℝ) (x : Point 2) :
    centered (r.rescale T h).K R x = T (centered r.K (R/h) (h⁻¹ • x)) := by
  simp only [rescale, centered, smul_sub, smul_smul]
  rw [show h⁻¹ * R = R/h by ring, show h⁻¹ * (2*R) = 2*(R/h) by ring]

theorem generator_rescale (hh : 0 < h) (R : ℝ) (x : Point 2) :
    generator (r.rescale T h).K (r.rescale T h).P R x =
      h • T (generator r.K r.P (R/h) (h⁻¹ • x)) := by
  rw [generator, generator, centered_rescale]
  simp only [rescale, LinearMap.smul_apply, LinearMap.comp_apply, map_sub, map_smul]
  match_scalars <;> field_simp

variable {r}

theorem Pullback.rescale (hg : r.Pullback L) (hh : 0 < h) :
    (r.rescale T h).Pullback (L*h) := by
  intro x R S hr hR hs hS
  have ha : L < 2 * (R/h) := by rw [← mul_div_assoc]; exact (lt_div_iff₀ hh).mpr hR
  have hb : L < 2 * (S/h) := by rw [← mul_div_assoc]; exact (lt_div_iff₀ hh).mpr hS
  rw [origin, generator_rescale _ _ hh, generator_rescale _ _ hh, smul_neg, smul_zero,
    hg _ _ _ (div_pos hr hh) ha (div_pos hs hh) hb, ← origin]
  simp only [Reading.rescale, LinearMap.smul_apply, LinearMap.comp_apply, realTimeVector,
    minkowski_diag_smul, Pi.smul_apply, smul_eq_mul, map_smul, map_sub, map_add]
  match_scalars <;> field_simp

end UniqueCFT.Diamond.Reading
end
