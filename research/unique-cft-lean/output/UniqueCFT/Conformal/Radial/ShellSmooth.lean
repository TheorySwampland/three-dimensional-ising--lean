module

public import UniqueCFT.Conformal.Radial.Coordinate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Passage from the norm at an enclosing sphere to a pointwise
bound at twice the radius, with a radius-independent constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (log)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {Δ : ℝ} (hcf : IsConformalField μ Δ)
    {R : ℝ}

include hμ in
theorem shell_project (hs : IsScaleCovariant μ Δ) (hR : 0 < R) (x : Ambient μ) :
    (sphereAt μ 0 R).starProjection x = move hs (-log R) (shell hs R x).val := by
  have hh := place_projection hμ hs 0 hR (move hs (log R) x)
  rw [place_apply,place_apply,shiftLp_zero,shiftLp_zero,← move_add,neg_add_cancel,move_zero] at hh
  exact hh

include hμ in
theorem shell_smooth :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ x ∈ localSpace μ (inside R),
      ∀ᵐ ω ∂μ.toMeasure, |((sphereAt μ 0 (2*R)).starProjection x) ω| ≤ C * ‖shell hcf.1 R x‖ := by
  obtain ⟨C,hC,h⟩ := S_bound hμ hcf.1 (Real.log_pos (by norm_num : (1:ℝ) < 2))
  refine ⟨C,hC,fun R hR x hx => ?_⟩
  have h₂ : 0 < 2*R := by positivity
  rw [shell_project hμ hcf.1 h₂,shell_grow hμ hcf hR (by linarith : R ≤ 2*R) hx,
    show log (2*R) - log R = log 2 by rw [Real.log_mul (by norm_num) hR.ne',add_sub_cancel_right]]
  let y := S hcf.1 (log 2) (shell hcf.1 R x)
  filter_upwards [move_ae hcf.1 (-log (2*R)) y.val,
    (sample_preserving hcf.1 (-log (2*R))).quasiMeasurePreserving.ae
      (h (shell hcf.1 R x))] with ω he hb
  rw [he]
  exact hb

end UniqueCFT.Radial
end
