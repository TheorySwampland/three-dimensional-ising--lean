module

public import UniqueCFT.Entropy.Loop.ForceRay
import Mathlib.Tactic.Linarith

/-! Transfer the single-step moment by its finite-window torque identity.
The escaping part of a ray moment is retained in the scalar cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Step

open Set MeasureTheory Filter TwoSided
open scoped Topology

/-- The finite single-step torque and the limiting corner coefficient. -/
structure Torque (S : Finset Site → ℝ) (θ : ℕ → ℝ) (τ : ℝ) : Prop where
  coefficient : Tendsto θ atTop (𝓝 τ)
  balance : ∀ n, ∀ d, 0 < d → 2 * moment S n d + wall (sample S n) d = d * θ n

variable {S : Finset Site → ℝ} {θ : ℕ → ℝ} {M τ d : ℝ}

namespace Torque

theorem tendsto_moment (h : Torque S θ τ) (hs : Submodular S) (hb : SiteBound S M)
    (hd : 0 < d) : Tendsto (fun n => 2 * moment S n d) atTop (𝓝 (cost S τ d)) := by
  refine ((h.coefficient.const_mul d).sub (tendsto_wall hs hb hd)).congr' ?_
  exact Eventually.of_forall fun n => (sub_eq_iff_eq_add.mpr (h.balance n d hd).symm)

theorem cost_nonneg (h : Torque S θ τ) (hs : Submodular S) (hb : SiteBound S M)
    (hd : 0 < d) : 0 ≤ cost S τ d :=
  ge_of_tendsto (h.tendsto_moment hs hb hd) (Eventually.of_forall fun n =>
    mul_nonneg two_pos.le (moment_nonneg hs hb n hd.le))

/-- Monotonicity of the full step cost, including any moment lost at
infinity. Monotonicity of the pointwise ray limit alone would not give
this conclusion. -/
theorem cost_mono (h : Torque S θ τ) (hs : Submodular S) (hb : SiteBound S M) :
    MonotoneOn (cost S τ) (Ioi 0) := by
  intro d hd e he hde
  exact le_of_tendsto_of_tendsto (h.tendsto_moment hs hb hd) (h.tendsto_moment hs hb he)
    (Eventually.of_forall fun n => mul_le_mul_of_nonneg_left
      (moment_order hs hb n (le_of_lt hd) (le_of_lt he) hde) two_pos.le)

end Torque
end UniqueCFT.Entropy.Sweep.Step
end
