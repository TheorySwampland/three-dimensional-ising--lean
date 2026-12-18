module

public import UniqueCFT.Observation.MaskReadout
public import StressTensor.Local.Score
import Mathlib.Tactic.Linarith

/-! Projection from a physical Hilbert space onto a finite family of
sensors. The ambient space need not carry a Gaussian probability law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {Ω E F H : Type*} [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def project (U : E →ₗᵢ[ℝ] H) : H →L[ℝ] E :=
  ContinuousLinearMap.adjoint U.toContinuousLinearMap

variable (U : E →ₗᵢ[ℝ] H)

theorem project_inner (x : E) (w : H) : ⟪project U w, x⟫ = ⟪w, U x⟫ :=
  ContinuousLinearMap.adjoint_inner_left U.toContinuousLinearMap x w

@[simp] theorem project_apply (x : E) : project U (U x) = x := by
  apply ext_inner_right ℝ
  intro v
  rw [project_inner, U.inner_map_map]

theorem project_norm (w : H) : ‖project U w‖ ≤ ‖w‖ := by
  have he := (le_abs_self _).trans (abs_real_inner_le_norm w (U (project U w)))
  rw [← project_inner, real_inner_self_eq_norm_sq, U.norm_map] at he
  nlinarith only [he,norm_nonneg (project U w),norm_nonneg w]

theorem project_dist (v w : H) : dist (project U v) (project U w) ≤ dist v w := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact project_norm U _

theorem project_eq (W : E →ₗᵢ[ℝ] F) : project W = readProjection W := by
  ext y
  apply ext_inner_right ℝ
  intro v
  rw [project_inner, readProjection_inner_left]

theorem score_projected (W : E →ₗᵢ[ℝ] F) (p : Ω → ℝ) (S V : Ω → E) (y : F) :
    score p S V (readProjection W y) = score p (W ∘ S) (W ∘ V) y := by
  simp only [score, posterior, Mixture.density_readProjection, Gaussian.kernel,
    Function.comp_apply, W.norm_map, inner_sub_right, readProjection_inner_right,
    W.inner_map_map]

end StressTensor.Local
end
